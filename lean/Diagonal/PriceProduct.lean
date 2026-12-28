-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceScalar
public import Diagonal.QuadraticMGFScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace Diagonal.Transition.Tilt
open Match.QuadraticMGF

variable {n : ℕ} {u : V n} {g : Fin n → ℝ → ℝ}

def coord (u x : V n) := ∑ i, u i * x i
def test (g : Fin n → ℝ → ℝ) (x : V n) := (∑ i, g i (x i)) / Real.sqrt n
def budget (s : ℝ) (n : ℕ) := s^2/6 + s^4 / n

theorem cont_coord (u : V n) : Continuous (coord u) := by unfold coord; fun_prop
theorem cont_test (hg : ∀ i, Residual (g i)) : Continuous (test g) :=
  (continuous_finsetSum _ fun i _ => (hg i).continuous.comp (continuous_apply i)).div_const _

theorem cube_int {h : V n → ℝ} (hc : Continuous h) :
    Integrable (fun x => h x * cube n x) :=
  Linear.continuous_int hc (cube_isLaw n).integrable cube_off_Q

/-- Taking a product of the perturbed scalar cube bounds. -/
theorem product (hu : Signed u) (hn : 0 < n) (hg : ∀ i, Residual (g i)) (s z : ℝ) :
    (∫ x, Real.exp (s * coord u x + z * test g x) * cube n x) ≤
      Real.exp (budget s n + 16*z^2) := by
  let t := fun i => s*u i
  let a := z / Real.sqrt n
  have he (x : V n) : Real.exp (s * coord u x + z * test g x) =
      ∏ i, Real.exp (t i * x i + a * g i (x i)) := by
    simp only [← Real.exp_sum,Finset.sum_add_distrib,coord,test,t,a,mul_assoc,← Finset.mul_sum]
    congr 1
    ring
  simp_rw [he]
  rw [Linear.box_eq (fun i y => Real.exp (t i * y + a * g i y))]
  refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun y =>
    mul_nonneg (Real.exp_nonneg _) (box_nn y)) (fun i _ => (hg i).mgf (t i) a)).trans ?_
  rw [← Real.exp_sum]
  have hi (i : Fin n) : (t i)^2/6 + ((t i)^4 + 16*a^2) =
      (budget s n + 16*z^2) / n := by
    have h0 : (t i)^2 = s^2 / n := by
      unfold t
      rw [← sq_abs,abs_mul,hu,mul_pow,sq_abs,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    unfold budget a
    rw [show (t i)^4 = ((t i)^2)^2 by ring,h0,div_pow z,Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    ring
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),le_refl]

/-- Gaussian linearization upgrades the two-parameter bound to a
square moment while preserving the sharp diagonal exponent. -/
theorem tilted_square (hu : Signed u) (hn : 0 < n) (hg : ∀ i, Residual (g i)) (s : ℝ) :
    (∫ x, Real.exp (s * coord u x + (test g x)^2/128) * cube n x) ≤
      2 * Real.exp (budget s n) := by
  let H := fun (x : V n) (z : ℝ) => Real.exp (s * coord u x + test g x / 8 * z) * cube n x
  have hc := cont_coord u
  have ht := cont_test hg
  have hm : Measurable (Function.uncurry H) := by
    exact (((measurable_const.mul (hc.measurable.comp measurable_fst)).add
      (((ht.measurable.comp measurable_fst).div_const 8).mul measurable_snd)).exp).mul
      ((cube_isLaw n).upper.measurable.comp measurable_fst)
  have he (x : V n) :
      (∫ z, H x z ∂gaussianReal 0 1) = Real.exp (s * coord u x + (test g x)^2/128) * cube n x := by
    simp only [H,Real.exp_add]
    rw [integral_mul_const, integral_const_mul, gaussian_linear,
      show (test g x / 8)^2 / 2 = (test g x)^2/128 by ring]
  have hi : Integrable (Function.uncurry H) (volume.prod (gaussianReal 0 1)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun x => ?_
      have hz : Integrable (fun z => Real.exp (test g x / 8 * z)) (gaussianReal 0 1) :=
        Integrable.of_integral_ne_zero (by rw [gaussian_linear]; positivity)
      simp only [Function.uncurry_apply_pair,H,Real.exp_add]
      exact (hz.const_mul _).mul_const _
    · have hpos (x : V n) (z : ℝ) : ‖H x z‖ = H x z :=
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x))
      simp only [Function.uncurry_apply_pair,hpos,he]
      exact cube_int (by fun_prop)
  have hswap := integral_integral_swap hi
  simp_rw [he] at hswap
  rw [hswap]
  have hi' : Integrable (fun z : ℝ => Real.exp (z^2/4)) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [gaussian_quarter]; positivity)
  refine (integral_mono hi.integral_prod_right (hi'.mul_const (Real.exp (budget s n))) ?_).trans ?_
  · intro z
    change (∫ x, H x z) ≤ Real.exp (z^2/4) * Real.exp (budget s n)
    have ha (x) : test g x / 8 * z = z/8 * test g x := by ring
    simp only [H,ha]
    exact (product hu hn hg s (z/8)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  · rw [integral_mul_const,gaussian_quarter]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.exp_nonneg _)

end Diagonal.Transition.Tilt
