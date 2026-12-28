-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsWeight

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open Match.QuadraticMGF (scoreAt score_cont score_mgf)
open scoped Matrix.Norms.Frobenius

/-- A one-sided exponential estimate suffices, by testing against the
actual matrix of excess moments divided by its Frobenius norm. -/
theorem charge {p w v C : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hc : w ≤ C) :
    w * v ≤ 48 * Real.log (1/p) * w + (48*p) * Real.exp (v/48) * C := by
  have h : v/48 - Real.log (1/p) ≤ p*Real.exp (v/48) := by
    have h' := Real.add_one_le_exp (v/48-Real.log (1/p))
    rw [Real.exp_sub,Real.exp_log (by positivity),one_div p,div_inv_eq_mul] at h'
    rw [one_div p]
    linarith
  linarith only [mul_le_mul_of_nonneg_right h hw,
    mul_le_mul_of_nonneg_left hc (mul_nonneg hp.le (Real.exp_pos (v/48)).le)]

variable (X : Cuts b M B)

theorem duplicate_bound {p : ℝ} (hp : 0 < p) (hk : Body (X.K n)) :
    ‖X.duplicate n‖ ≤ Real.sqrt n * (48*Real.log (1/p)*(∫ x, X.excessCount n x) + 96*p*M.k) := by
  have hi := (X.excess_integral (g:=fun _ => 1) continuous_const hk).1
  simp only [mul_one] at hi
  by_cases hD : X.duplicate n = 0
  · rw [hD,norm_zero]
    by_cases hp' : p ≤ 1
    · have hl : 0 ≤ Real.log (1/p) := Real.log_nonneg ((one_le_div hp).mpr hp')
      have h0 : 0 ≤ ∫ x, X.excessCount n x := integral_nonneg (fun x : V n => (X.excess_bounds x).1)
      positivity
    have hm : (∫ x, X.excessCount n x) ≤ M.k := by
      have hh := integral_mono hi ((cube_isLaw n).integrable.const_mul (M.k:ℝ))
        (fun x => (X.excess_bounds x).2)
      rwa [integral_const_mul,(cube_isLaw n).mass,mul_one] at hh
    rw [one_div,Real.log_inv]
    have hl := Real.log_nonneg (le_of_not_ge hp')
    apply mul_nonneg (Real.sqrt_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hm hl, mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos hp) (Nat.cast_nonneg (α:=ℝ) M.k),
      Nat.cast_nonneg (α:=ℝ) M.k, mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) M.k)]
  obtain ⟨A,ha,he⟩ := normalized_pairing _ hD
  rw [← he, X.excess_pairing A hk]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let g (x) := Real.exp (scoreAt A x / 48) * cube n x
  have hg : Integrable g := Match.cube_product_int ((score_cont A).div_const _).rexp
  have h1 := hi.const_mul (48*Real.log (1/p))
  have h2 := hg.const_mul (48*p*M.k)
  have hh : (∫ x, X.excessCount n x * scoreAt A x) ≤
      ∫ x, 48*Real.log (1/p)*X.excessCount n x + (48*p*M.k)*g x := by
    apply integral_mono (X.excess_integral (score_cont A) hk).1 (h1.add h2)
    intro x
    have h := charge (v:=scoreAt A x) hp (X.excess_bounds x).1 (X.excess_bounds x).2
    change X.excessCount n x * scoreAt A x ≤ 48*Real.log (1/p)*X.excessCount n x + (48*p*M.k)*g x
    unfold g
    linarith only [h]
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul] at hh
  have hle : (∫ x, g x) ≤ 2 := score_mgf ha
  linarith only [hh,mul_le_mul_of_nonneg_left hle (show 0 ≤ 48*p*M.k by positivity)]

theorem moment_overlap (hb : 0 < b) : X.MomentOverlap := by
  have h := (((nominal hb).2.2.mul (X.excess_mass hb)).const_mul 48).add
    ((root_rate_zero b).mul_const ((96:ℝ)*M.k))
  rw [mul_zero,mul_zero,zero_mul,zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [rate_pos hb, X.bodies] with n hp hk
  rw [norm_sub_rev]
  refine (X.duplicate_bound hp hk.1).trans_eq ?_
  unfold scale
  field_simp

end Diagonal.Envelope.Cuts
