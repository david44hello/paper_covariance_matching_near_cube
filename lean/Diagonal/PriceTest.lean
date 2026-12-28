-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

def endpointWeight (x : ℝ) := max 0 (1-x^2) ^ 2 / 4
def endpointSlope (x : ℝ) := -x * max 0 (1-x^2)

private lemma endpoint_polynomial_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ 2 / 4)
      (-x * (1 - x ^ 2)) x := by
  convert
    (((hasDerivAt_const x (1 : ℝ)).sub
      ((hasDerivAt_id x).pow 2)).pow 2).div_const 4 using 1 <;>
    (try funext y) <;>
    simp only [Pi.pow_apply, Pi.sub_apply, 
      id_eq]
  ring

private lemma endpointWeight_deriv_boundary {x : ℝ} (hx : 1 - x ^ 2 = 0) :
    HasDerivAt endpointWeight 0 x := by
  have hp :
      HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ 2 / 4) 0 x := by
    simpa only [hx, mul_zero] using endpoint_polynomial_deriv x
  have hbound (y : ℝ) :
      |slope endpointWeight x y| ≤
        |slope (fun z : ℝ => (1 - z ^ 2) ^ 2 / 4) x y| := by
    have hsq : (max 0 (1 - y ^ 2)) ^ 2 ≤ (1 - y ^ 2) ^ 2 := by
      rcases le_total 0 (1 - y ^ 2) with hy | hy
      · simp [max_eq_right hy]
      · simpa [max_eq_left hy] using sq_nonneg (1 - y ^ 2)
    simp only [slope_def_field, endpointWeight]
    rw [hx]
    norm_num only [max_self, zero_pow, zero_div, sub_zero]
    simpa only [abs_div,
      abs_of_nonneg (sq_nonneg (max 0 (1 - y ^ 2))),
      abs_of_nonneg (sq_nonneg (1 - y ^ 2)),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] using
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 4))
        (abs_nonneg (y - x))
  have ht :
      Tendsto
        (fun y : ℝ => |slope (fun z : ℝ => (1 - z ^ 2) ^ 2 / 4) x y|)
        (𝓝[≠] x) (𝓝 (0 : ℝ)) := by
    simpa using hp.tendsto_slope.abs
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with y hy
  have hy' :
      |slope (fun z : ℝ => (1 - z ^ 2) ^ 2 / 4) x y| < ε := by
    simpa [Real.dist_eq] using hy
  simpa only [Real.dist_eq, sub_zero] using
    lt_of_le_of_lt (hbound y) hy'

theorem endpointWeight_deriv (x : ℝ) :
    HasDerivAt endpointWeight (endpointSlope x) x := by
  rcases lt_trichotomy (1 - x ^ 2) 0 with hneg | hzero | hpos
  · simp only [endpointSlope, max_eq_left (le_of_lt hneg), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    have hn : ∀ᶠ y : ℝ in 𝓝 x, 1 - y ^ 2 < 0 :=
      (show ContinuousAt (fun y : ℝ => 1 - y ^ 2) x by
        fun_prop).eventually (Iio_mem_nhds hneg)
    filter_upwards [hn] with y hy
    simp [endpointWeight, max_eq_left (le_of_lt hy)]
  · simpa [endpointSlope, hzero] using endpointWeight_deriv_boundary hzero
  · simp only [endpointSlope, max_eq_right (le_of_lt hpos)]
    have hd :
        HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ 2 / 4)
          (-x * (1 - x ^ 2)) x :=
      endpoint_polynomial_deriv x
    apply hd.congr_of_eventuallyEq
    have hn : ∀ᶠ y : ℝ in 𝓝 x, 0 < 1 - y ^ 2 :=
      (show ContinuousAt (fun y : ℝ => 1 - y ^ 2) x by
        fun_prop).eventually (Ioi_mem_nhds hpos)
    filter_upwards [hn] with y hy
    simp only [endpointWeight, max_eq_right (le_of_lt hy)]

theorem endpointSlope_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt endpointSlope (3 * x^2 - 1) x := by
  rcases abs_lt.mp hx with ⟨hxlo, hxhi⟩
  have hpos : 0 < 1 - x ^ 2 := by
    have hp : 0 < (1 - x) * (1 + x) :=
      mul_pos (sub_pos.mpr hxhi) (by linarith)
    nlinarith
  have hd :
      HasDerivAt (fun y : ℝ => -y * (1 - y ^ 2)) (3 * x ^ 2 - 1) x := by
    convert
      (hasDerivAt_id x).neg.mul
        ((hasDerivAt_const x (1 : ℝ)).sub
          ((hasDerivAt_id x).pow 2)) using 1 <;>
      (try funext y) <;>
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.mul_apply, id_eq]
    ring
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ y : ℝ in 𝓝 x, 0 < 1 - y ^ 2 :=
    (show ContinuousAt (fun y : ℝ => 1 - y ^ 2) x by
      fun_prop).eventually (Ioi_mem_nhds hpos)
  filter_upwards [hn] with y hy
  simp only [endpointSlope, max_eq_right (le_of_lt hy)]

private lemma endpoint_max_on_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    max 0 (1 - x ^ 2) = 1 - x ^ 2 := by
  apply max_eq_right
  have h₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h₂ : 0 ≤ 1 + x := by linarith [hx.1]
  nlinarith [mul_nonneg h₁ h₂]

theorem endpoint_integrals :
    (∫ x : ℝ in Icc (-1) 1, endpointWeight x) / 2 = 2 / 15 ∧
    (∫ x : ℝ in Icc (-1) 1, x * endpointSlope x) / 2 = -(2 / 15) := by
  have hwderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => y / 4 - y ^ 3 / 6 + y ^ 5 / 20)
        ((1 - x ^ 2) ^ 2 / 4) x := by
    convert
      (((hasDerivAt_id x).div_const 4).sub
        (((hasDerivAt_id x).pow 3).div_const 6)).add
        (((hasDerivAt_id x).pow 5).div_const 20) using 1 <;>
      (try funext y) <;>
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, 
        id_eq]
    ring
  have hsderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => y ^ 5 / 5 - y ^ 3 / 3)
        (x * (-x * (1 - x ^ 2))) x := by
    convert
      (((hasDerivAt_id x).pow 5).div_const 5).sub
        (((hasDerivAt_id x).pow 3).div_const 3) using 1 <;>
      (try funext y) <;>
      simp only [Pi.pow_apply, Pi.sub_apply, 
        id_eq]
    ring
  have hwval :
      (∫ x : ℝ in (-1)..1, (1 - x ^ 2) ^ 2 / 4) = 4 / 15 := by
    convert
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hwderiv x)
        ((show Continuous (fun x : ℝ => (1 - x ^ 2) ^ 2 / 4) by
          fun_prop).intervalIntegrable (-1) 1)) using 1
    norm_num
  have hsval :
      (∫ x : ℝ in (-1)..1, x * (-x * (1 - x ^ 2))) = -(4 / 15) := by
    convert
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hsderiv x)
        ((show Continuous (fun x : ℝ => x * (-x * (1 - x ^ 2))) by
          fun_prop).intervalIntegrable (-1) 1)) using 1
    norm_num
  have hw :
      (∫ x : ℝ in Icc (-1) 1, endpointWeight x) =
        ∫ x : ℝ in (-1)..1, (1 - x ^ 2) ^ 2 / 4 := by
    calc
      _ = ∫ x : ℝ in Icc (-1) 1, (1 - x ^ 2) ^ 2 / 4 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        simp only [endpointWeight, endpoint_max_on_Icc hx]
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hs :
      (∫ x : ℝ in Icc (-1) 1, x * endpointSlope x) =
        ∫ x : ℝ in (-1)..1, x * (-x * (1 - x ^ 2)) := by
    calc
      _ = ∫ x : ℝ in Icc (-1) 1, x * (-x * (1 - x ^ 2)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        simp only [endpointSlope, endpoint_max_on_Icc hx]
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  constructor
  · rw [hw, hwval]
    norm_num
  · rw [hs, hsval]
    norm_num

end Diagonal
