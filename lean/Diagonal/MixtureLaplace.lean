-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.GaussianRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace Diagonal.GaussianRows.Mixture

/-! §15. A Gaussian integral for the Laplace kernel. -/

/-- At the null point h = 0, Lean's total division gives the value 1. -/
def kernel (y h : ℝ) := Real.exp (-(y ^ 2 / (2 * h ^ 2)))

lemma kernel_pos (y h : ℝ) : 0 < kernel y h := Real.exp_pos _

lemma kernel_le_one (y h : ℝ) : kernel y h ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma kernel_integrable (y : ℝ) : Integrable (kernel y) (gaussianReal 0 1) :=
  Envelope.bounded_integrable (by unfold kernel; fun_prop)
    (fun h => (kernel_pos y h).le) (kernel_le_one y)

private lemma kernel_deriv (y h : ℝ) :
    HasDerivAt (fun z => kernel z h) (-(y / h ^ 2 * kernel y h)) y := by
  have hd := ((((hasDerivAt_id' y).pow 2).div_const (2 * h ^ 2)).neg).exp
  unfold kernel
  convert hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private lemma deriv_bound {y z : ℝ} (hy : 0 < y) (hz : y / 2 < z) (h : ℝ) :
    ‖-(z / h ^ 2 * kernel z h)‖ ≤ 4 / y := by
  have hp : 0 < z := by linarith
  have hq : 0 ≤ z / h ^ 2 * kernel z h :=
    mul_nonneg (by positivity) (kernel_pos _ _).le
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg hq, le_div_iff₀ hy]
  let u := z ^ 2 / (2 * h ^ 2)
  have hu : u * kernel z h ≤ 1 := by
    change u * Real.exp (-u) ≤ 1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    linarith [Real.add_one_le_exp u]
  calc
    _ ≤ z / h ^ 2 * kernel z h * (2 * z) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    _ = 4 * (u * kernel z h) := by unfold u; ring
    _ ≤ _ := by linarith only [hu]


/-- The substitution h ↦ y/h preserves each open half-line. Their union
omits just the null point at which the Jacobian formula is singular. -/
private lemma reciprocal_integral {y : ℝ} (hy : 0 < y) :
    (∫ h, y / h ^ 2 * kernel y h ∂gaussianReal 0 1) =
      ∫ h, kernel y h ∂gaussianReal 0 1 := by
  let s := Iio (0 : ℝ) ∪ Ioi (0 : ℝ)
  have hs : MeasurableSet s := measurableSet_Iio.union measurableSet_Ioi
  have hn (x : ℝ) : x ∈ s ↔ x ≠ 0 := by
    simp only [s, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt.symm
  have hne : ∀ᵐ h : ℝ, h ≠ 0 := by simp [ae_iff]
  have hfull : s =ᵐ[(volume : Measure ℝ)] univ := by
    filter_upwards [hne] with x hx
    exact iff_of_true ((hn x).mpr hx) (mem_univ x)
  let f := fun h => y / h
  have hf : Function.Involutive f := fun _ => div_div_cancel₀ hy.ne'
  have hmaps : MapsTo f s s := by
    rintro h (hh | hh)
    · exact Or.inl (div_neg_of_pos_of_neg hy hh)
    · exact Or.inr (div_pos hy hh)
  have him : f '' s = s := by
    refine hmaps.image_subset.antisymm fun h hh => ?_
    exact ⟨f h, hmaps hh, hf h⟩
  have hd (h : ℝ) (hh : h ∈ s) : HasDerivWithinAt f (-(y / h ^ 2)) s h := by
    have hh' := (hn h).mp hh
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_const h y).div (hasDerivAt_id' h) hh' using 1
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  let g := fun h => gaussianPDFReal 0 1 h • kernel y h
  have he := integral_image_eq_integral_abs_deriv_smul
    (f' := fun h => -(y / h ^ 2)) hs hd hf.injective.injOn g
  rw [him, setIntegral_congr_set hfull, setIntegral_congr_set hfull,
    setIntegral_univ, setIntegral_univ] at he
  change _ = ∫ h, g h
  rw [he]
  refine integral_congr_ae ?_
  filter_upwards [hne] with h hh
  have heq : g (f h) = gaussianPDFReal 0 1 h * kernel y h := by
    simp only [g, f, gaussianPDFReal, kernel, smul_eq_mul, sub_zero, NNReal.coe_one,
      mul_one, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (show 0 ≤ y / h ^ 2 by positivity)]
  simp only [smul_eq_mul]
  ring

def mean (y : ℝ) := ∫ h, kernel y h ∂gaussianReal 0 1

private lemma mean_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt mean (-(mean y)) y := by
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := fun z h => -(z / h ^ 2 * kernel z h))
    (Ioi_mem_nhds (show y / 2 < y by linarith))
    (Eventually.of_forall fun z => (kernel_integrable z).aestronglyMeasurable)
    (kernel_integrable y) (by unfold kernel; fun_prop)
    (Eventually.of_forall fun h z hz => deriv_bound hy hz h)
    (integrable_const (4 / y)) (Eventually.of_forall fun h z _ => kernel_deriv z h)).2
  rw [integral_neg, reciprocal_integral hy] at hd
  exact hd

private lemma mean_continuous : Continuous mean := by
  apply continuous_of_dominated (F := kernel)
    (fun y => (kernel_integrable y).aestronglyMeasurable) _ (integrable_const (1 : ℝ))
  · exact Eventually.of_forall fun h => continuous_iff_continuousAt.mpr
      fun y => (kernel_deriv y h).continuousAt
  · exact fun y => Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
      exact kernel_le_one y h

/-- The mixture identity, including the endpoint by dominated convergence. -/
theorem laplace_kernel {y : ℝ} (hy : 0 ≤ y) :
    (∫ h, kernel y h ∂gaussianReal 0 1) = Real.exp (-y) := by
  have h0 : mean 0 = 1 := by simp [mean, kernel]
  change mean y = _
  rcases hy.eq_or_lt with rfl | hy
  · simpa using h0
  let F := fun x => mean x * Real.exp x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F 0 x := by
    convert (mean_deriv hx).mul (Real.hasDerivAt_exp x) using 1
    ring
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope F hy
    (mean_continuous.mul Real.continuous_exp).continuousOn
    (fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt)
  rw [(hd x hx.1).deriv, sub_zero] at he
  have he' : F y = F 0 := sub_eq_zero.mp
    ((div_eq_zero_iff.mp he.symm).resolve_right hy.ne')
  simp only [F, h0, Real.exp_zero, mul_one] at he'
  rw [Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos _).ne']
  exact he'

end Diagonal.GaussianRows.Mixture
