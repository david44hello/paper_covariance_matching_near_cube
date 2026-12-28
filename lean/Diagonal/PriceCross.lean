-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceScale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Tilt

variable {n : ℕ} {f : Density n}
def sqAvg (f X : Density n) := ∫ x, X x ^ 2 ∂omittedLaw f
def cross (f X Y : Density n) := ∫ x, X x * Y x ∂omittedLaw f

/-- Cauchy with a harmless unit slack, including vanishing variances. -/
theorem cross_bound (hf : IsLaw f) {X Y : Density n} (hx : Continuous X) (hy : Continuous Y) :
    cross f X Y ^ 2 ≤ sqAvg f X * (1 + sqAvg f Y) := by
  let b := 1 + sqAvg f Y
  let a := cross f X Y
  have hb : 0 < b := add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => sq_nonneg _)
  have h1 := omitted_test hf (g := fun x => X x ^ 2) (hx.pow 2)
  have h2 := omitted_test hf (g := fun x => Y x ^ 2) (hy.pow 2)
  have h3 := omitted_test hf (show Continuous (fun x => X x * Y x) from hx.mul hy)
  have h := integral_mono (h3.const_mul (2*b*a)) ((h1.const_mul (b^2)).add (h2.const_mul (a^2)))
    (by
      intro x
      simp only [Pi.add_apply]
      linarith only [sq_nonneg (b*X x - a*Y x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (h1.const_mul _) (h2.const_mul _),integral_const_mul,
    integral_const_mul] at h
  change 2*b*a*a ≤ b^2*sqAvg f X + a^2*sqAvg f Y at h
  have hh : sqAvg f Y ≤ b := le_add_of_nonneg_left zero_le_one
  apply le_of_mul_le_mul_left _ hb
  change b*a^2 ≤ b*(sqAvg f X * b)
  linarith only [h,mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

theorem cross_limit {F X Y : Family} {c : ℝ} (hF : ∀ᶠ n in atTop, IsLaw (F n) ∧ 0 < eta F n)
    (ha : small (eta F)) (hx : ∀ n, Continuous (X n)) (hy : ∀ n, Continuous (Y n))
    (hx0 : Tendsto (fun n => sqAvg (F n) (X n) / L (F n)) atTop (𝓝 0))
    (hy0 : Tendsto (fun n => sqAvg (F n) (Y n) / L (F n)) atTop (𝓝 c)) :
    Tendsto (fun n => cross (F n) (X n) (Y n) / L (F n)) atTop (𝓝 0) := by
  have hL : Tendsto (fun n => 1 / L (F n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (CapScale.log_inv_atTop ha)
  have hlim := (hx0.mul (hL.add hy0)).sqrt
  rw [zero_mul,Real.sqrt_zero] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hF] with n hn
  rw [sub_zero,Real.norm_eq_abs, ← add_div, div_mul_div_comm]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,div_pow,sq (L _)]
  exact div_le_div_of_nonneg_right (cross_bound hn.1 (hx n) (hy n)) (mul_self_nonneg _)

end Diagonal.Transition.Tilt
