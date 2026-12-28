-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsPair

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open Diagonal.Transition.CapOrder (lap lap_bounds w k ell w_eq w_zero ell_top k_top
  Rate tilt scaled tilt_exp)
variable {a : ℕ → ℝ} {u v : ∀ n, V n} {c r : ℝ}

/-- Control the second moment above a raised threshold by the same two
exponential moments that control its probability. -/
theorem scalar_majorant {z d : ℝ} (hd : 0 < d) (hz : 2 ≤ z*d) (x : ℝ) :
    x^2 ≤ d^2*(1 + Real.exp (-(z*d))*Real.exp (z*x) +
      Real.exp (-(z*d))*Real.exp (z*(-x))) := by
  have hx : 0 ≤ Real.exp (-(z*d))*Real.exp (z*x) := by positivity
  have hy : 0 ≤ Real.exp (-(z*d))*Real.exp (z*(-x)) := by positivity
  rcases le_total |x| d with h|h
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h1
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg d) (by linarith))
  have h2 : |x|/d ≤ Real.exp (|x|/d-1) := by linarith [Real.add_one_le_exp (|x|/d-1)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [div_pow,sq_abs,sq (Real.exp _), ← Real.exp_add] at h3
  have h4 : (|x|/d-1)+(|x|/d-1) ≤ -(z*d)+z*|x| := by
    apply le_of_mul_le_mul_right _ hd
    rw [add_mul,sub_mul,div_mul_cancel₀ _ hd.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)]
  rw [mul_comm (d^2),← div_le_iff₀ (by positivity : 0 < d^2)]
  refine h3.trans ((Real.exp_le_exp.mpr h4).trans ?_)
  rw [Real.exp_add]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h];linarith
  rw [abs_of_nonpos h];linarith

def squareMass (v : V n) (S : Set (V n)) :=
  Real.sqrt n * ∫ x in S, cube n x * (3*(v ⬝ᵥ x)^2)

theorem sq_upper {v : V n} {S : Set (V n)} {z d : ℝ} (hn : 0 < n)
    (hd : 0 < d) (hz : 2 ≤ z*d) :
    squareMass v S ≤ Real.sqrt n * (3*d^2/n) *
      ((∫ x in S, cube n x) + boundMG v z d + boundMG (-v) z d) := by
  let e := Real.exp (-(z*d))
  let E (u : V n) (x : V n) := Real.exp (z*form u x)*cube n x
  have hi (u : V n) : Integrable (E u) := gen_int u z
  have h₁ := (cube_isLaw n).integrable
  have h₂ (u) := (hi u).const_mul e
  have h₃ : Integrable (fun x => cube n x + e*E v x) := h₁.add (h₂ _)
  have h₄ : Integrable (fun x => cube n x + e*E v x + e*E (-v) x) := h₃.add (h₂ _)
  have h₅ := h₄.const_mul (3*d^2/n)
  have h₆ (u : V n) : (∫ x in S, e*E u x) ≤ boundMG u z d := by
    apply le_trans (setIntegral_le_integral (h₂ u) (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x))))
    rw [integral_const_mul,boundMG,mul_comm]
    exact le_rfl
  rw [squareMass,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (integral_mono (cube_test (g:=fun x => 3*(v ⬝ᵥ x)^2)
    (continuous_const.mul ((dot_cont v).pow 2))).integrableOn h₅.integrableOn ?_).trans ?_
  swap
  · rw [integral_const_mul, integral_add h₃.integrableOn (h₂ _).integrableOn,
      integral_add h₁.integrableOn (h₂ _).integrableOn]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (h₆ _)) (h₆ _)) (by positivity)
  intro x
  have h := scalar_majorant hd hz (form v x)
  rw [show form v x ^ 2 = n * (v ⬝ᵥ x)^2 by rw [form,mul_pow, Real.sq_sqrt (by positivity)]] at h
  have he : form (-v) x = -form v x := by simp [form]
  change cube n x * (3*(v ⬝ᵥ x)^2) ≤ (3*d^2/n)*(cube n x + e*E v x + e*E (-v) x)
  unfold E e
  rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [mul_le_mul_of_nonneg_right h ((cube_isLaw n).nonneg x)]

theorem sq_lower {v : V n} {S : Set (V n)} {d : ℝ} (hn : 0 < n)
    (hm : MeasurableSet S) (hd : 0 < d) (h : ∀ x ∈ S, d ≤ |form v x|) :
    Real.sqrt n * (3*d^2/n) * (∫ x in S, cube n x) ≤ squareMass v S := by
  rw [squareMass,mul_assoc,← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply setIntegral_mono_on ((cube_isLaw n).integrable.const_mul _).integrableOn
    (cube_test (g:=fun x => 3*(v ⬝ᵥ x)^2) (continuous_const.mul ((dot_cont v).pow 2))).integrableOn hm
  intro x hx
  have hh := pow_le_pow_left₀ hd.le (h x hx) 2
  rw [sq_abs,form,mul_pow,Real.sq_sqrt (by positivity)] at hh
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ ((cube_isLaw n).nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [hh]


def removed (S : Set (V n)) : Sq n := Matrix.of fun i j =>
  Real.sqrt n * ∫ x in S, cube n x * (3*x i*x j - (1:Sq n) i j)

def pairing (A D : Sq n) := ∑ i, ∑ j, A i j * D i j

theorem pairing_removed (S : Set (V n)) (A : Sq n) :
    pairing A (removed S) =
      Real.sqrt n * ∫ x in S, cube n x *
        (∑ i, ∑ j, A i j * (3*(x i*x j) - (1:Sq n) i j)) := by
  let G (i j : Fin n) (x : V n) := cube n x * (A i j * (3*(x i*x j) - (1:Sq n) i j))
  have hi (i j) : Integrable (G i j) :=
    cube_test (g:=fun x => A i j * (3*(x i*x j) - (1:Sq n) i j)) (by fun_prop)
  simp only [pairing,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => hi i j)).integrableOn),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).integrableOn),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (x) : G i j x = A i j * (cube n x * (3*x i*x j - (1:Sq n) i j)) := by
    unfold G; ring
  change A i j * (Real.sqrt n * _) = Real.sqrt n * ∫ x in S, G i j x
  simp_rw [he,integral_const_mul]
  ring

theorem projected {v : V n} (hv : v ⬝ᵥ v = 1) (S : Set (V n)) :
    v ⬝ᵥ (removed S *ᵥ v) = squareMass v S - Real.sqrt n * (∫ x in S, cube n x) := by
  have he : v ⬝ᵥ (removed S *ᵥ v) = pairing (vecMulVec v v) (removed S) := by
    simp only [dotProduct,mulVec,pairing,vecMulVec_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hg (x : V n) : (∑ i, ∑ j, vecMulVec v v i j * (3*(x i*x j) - (1:Sq n) i j)) =
      3*(v ⬝ᵥ x)^2 - 1 := by
    simp only [vecMulVec_apply, mul_sub,Finset.sum_sub_distrib,Matrix.one_apply,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← show (∑ i, v i*v i) = 1 from hv]
    congr 1
    rw [dotProduct,sq,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he,pairing_removed,squareMass]
  simp_rw [hg,mul_sub,mul_one]
  rw [integral_sub (cube_test (g:=fun x => 3*(v ⬝ᵥ x)^2)
    (continuous_const.mul ((dot_cont v).pow 2))).integrableOn
    (cube_isLaw n).integrable.integrableOn, mul_sub]

end Diagonal.Envelope.Cuts
