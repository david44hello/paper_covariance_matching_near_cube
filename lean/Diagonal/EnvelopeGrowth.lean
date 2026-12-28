-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeUpper
public import Diagonal.EnvelopeLower
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {a b : ℝ}

theorem phi_integrable (hb : 0 ≤ b) :
    Integrable (fun x : ℝ => Real.exp (-(b / (2 * Real.sqrt 3)) * |x|)) (gaussianReal 0 1) :=
  bounded_integrable (by fun_prop) (fun _ => (Real.exp_pos _).le)
    (fun _ => Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _)))

theorem phi_pos (hb : 0 ≤ b) : 0 < Phi b := integral_exp_pos (phi_integrable hb)

theorem phi_antitone (ha : 0 ≤ a) (hab : a ≤ b) : Phi b ≤ Phi a := by
  apply integral_mono (phi_integrable (ha.trans hab)) (phi_integrable ha)
  intro x
  dsimp only
  gcongr

theorem phi_lt_one (hb : 0 < b) : Phi b < 1 := by
  let μ := gaussianReal 0 1
  let f (x : ℝ) := Real.exp (-(b / (2 * Real.sqrt 3)) * |x|)
  have hi : Integrable f μ := phi_integrable hb.le
  have hu (x : ℝ) : f x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _))
  have h : 0 < ∫ x, 1 - f x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg (fun x => sub_nonneg.mpr (hu x))) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hu x))
      ((integrable_const _).sub hi)).mp hz.symm
    let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    obtain ⟨x, hx, hx'⟩ := (he.and (μ.ae_ne 0)).exists
    have hlt : f x < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (abs_pos.mpr hx'))
    exact (sub_pos.mpr hlt).ne' hx
  rw [integral_sub (integrable_const _) hi] at h
  simpa [Phi, f, μ] using (sub_pos.mp h)

theorem Psi_pos (hb : 0 < b) : 0 < Psi b :=
  (Real.exp_pos _).trans_le (exp_le_Psi hb)

theorem Psi_le_Phi (hb : 0 ≤ b) : Psi b ≤ Phi b := by
  simpa using Psi_le_flat hb 1 one_pos

theorem flat_floor (hb : 1 ≤ b) :
    Psi b ≤ Phi 1 ^ ⌊b ^ (2 / 3 : ℝ)⌋₊ := by
  have hb' : 0 < b := by linarith
  let r := b ^ (2 / 3 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hb (by norm_num)
  let k := ⌊r⌋₊
  have hk : 0 < k := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ r by simpa using hr)
  have hk' : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hroot : (k : ℝ) * Real.sqrt k ≤ b := by
    apply le_of_sq_le_sq _ hb'.le
    rw [mul_pow, Real.sq_sqrt (by positivity), cube_power hb', ← pow_succ]
    exact pow_le_pow_left₀ (by positivity) hk' 3
  refine (Psi_le_flat hb'.le k hk).trans (pow_le_pow_left₀ (phi_pos (by positivity)).le ?_ k)
  exact phi_antitone zero_le_one ((one_le_div (by positivity)).mpr hroot)

theorem log_bounds (hb : 1 ≤ b) :
    (-Real.log (Phi 1) / 2) * b ^ (2 / 3 : ℝ) ≤ -Real.log (Psi b) ∧
    -Real.log (Psi b) ≤ (25 / 24) * b ^ (2 / 3 : ℝ) := by
  have hb' : 0 < b := by linarith
  let r := b ^ (2 / 3 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hb (by norm_num)
  have hfl : r / 2 ≤ ⌊r⌋₊ := by
    have h : 1 ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (n := 1) (by simpa using hr))
    linarith [Nat.lt_floor_add_one r]
  constructor
  · have h := Real.log_le_log (Psi_pos hb') (flat_floor hb)
    rw [Real.log_pow] at h
    have hn := Real.log_neg (phi_pos zero_le_one) (phi_lt_one one_pos)
    change -Real.log (Phi 1) / 2 * r ≤ _
    change Real.log (Psi b) ≤ (⌊r⌋₊ : ℝ) * Real.log (Phi 1) at h
    linarith [mul_le_mul_of_nonpos_right hfl hn.le]
  · have h := Real.log_le_log (Real.exp_pos _) (exp_le_Psi hb')
    rw [Real.log_exp] at h
    linarith

/-- Absolute constants in the last comparison in Theorem 16.1. -/
theorem growth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : ℝ, 1 ≤ b →
      c * b ^ (2 / 3 : ℝ) ≤ -Real.log (Psi b) ∧
      -Real.log (Psi b) ≤ C * b ^ (2 / 3 : ℝ) :=
  ⟨-Real.log (Phi 1) / 2, 25 / 24, div_pos (neg_pos.mpr (Real.log_neg (phi_pos zero_le_one)
    (phi_lt_one one_pos))) zero_lt_two, by norm_num, fun _ => log_bounds⟩

end Envelope
end Diagonal
