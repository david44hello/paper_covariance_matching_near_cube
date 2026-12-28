-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Tilt

def radial (x : ℝ) := 3*x^2 - 1
def centeredWeight (x : ℝ) := endpointWeight x - 2/15
def correctedSlope (x : ℝ) := endpointSlope x + (2/5)*x

theorem avg_moment : avg (fun x => x*x) = 1/3 := Linear.box_sq

theorem avg_weight : avg endpointWeight = 2/15 := by
  unfold avg
  rw [Linear.box_mul,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, ← endpoint_integrals.1]
  ring

theorem avg_slope : avg (fun x => x * endpointSlope x) = -(2/15) := by
  unfold avg
  rw [Linear.box_mul (fun x => x * endpointSlope x),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, ← endpoint_integrals.2]
  ring

theorem radial_test : Residual radial := by
  refine ⟨by unfold radial; fun_prop,?_,?_,?_⟩
  · intro x hx
    unfold radial
    rw [abs_le]
    constructor <;> nlinarith [sq_abs x,abs_nonneg x]
  · have h : radial = fun x => 3*(x*x) - 1 := by ext x; simp [radial,sq]
    rw [h,avg_sub (by fun_prop) continuous_const,avg_mul,avg_moment,avg_const]
    norm_num
  · exact avg_odd (fun x => by simp [radial])

theorem weight_test : Residual centeredWeight := by
  have hc : Continuous endpointWeight := by unfold endpointWeight; fun_prop
  refine ⟨hc.sub continuous_const,?_,?_,?_⟩
  · intro x hx
    have hu : 0 ≤ 1 - x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    unfold centeredWeight endpointWeight
    rw [max_eq_right hu,abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (1-x^2)]
  · unfold centeredWeight
    rw [avg_sub hc continuous_const,avg_weight,avg_const,sub_self]
  · exact avg_odd (fun x => by simp [centeredWeight,endpointWeight])

theorem slope_test : Residual correctedSlope := by
  have hc : Continuous endpointSlope := by unfold endpointSlope; fun_prop
  refine ⟨hc.add (continuous_const.mul continuous_id),?_,?_,?_⟩
  · intro x hx
    have h1 : 0 ≤ 1 - x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    unfold correctedSlope
    refine (abs_add_le _ _).trans ?_
    rw [endpointSlope,max_eq_right h1,abs_mul,abs_neg,abs_of_nonneg h1,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/5)]
    nlinarith [mul_nonneg (abs_nonneg x) (sq_nonneg x)]
  · exact avg_odd (fun x => by simp [correctedSlope,endpointSlope]; ring)
  · have h : (fun x => x * correctedSlope x) =
        fun x => x * endpointSlope x + (2/5)*(x*x) := by
      ext x
      unfold correctedSlope
      ring
    rw [h,avg_add (by fun_prop) (by fun_prop),avg_slope,avg_mul,avg_moment]
    norm_num

theorem Residual.sign {g : ℝ → ℝ} (hg : Residual g) (a : ℝ) (ha : |a| = 1) :
    Residual (fun x => a*g x) := by
  refine ⟨continuous_const.mul hg.continuous,?_,?_,?_⟩
  · intro x hx
    rw [abs_mul,ha,one_mul]
    exact hg.bound x hx
  · rw [avg_mul,hg.centered,mul_zero]
  · simp only [mul_left_comm _ a,avg_mul,hg.orthogonal,mul_zero]

end Diagonal.Transition.Tilt
