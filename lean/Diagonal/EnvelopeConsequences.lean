-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeGrowth
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

/-- Dilation of the Gaussian density gives a uniform inverse-linear lower
bound for the single-block profile. -/
theorem phi_lower {b : ℝ} (hb : 1 ≤ b) : Phi 1 / b ≤ Phi b := by
  have hp : 0 < b := by linarith
  let g := fun (a x : ℝ) => gaussianPDFReal 0 1 x *
    Real.exp (-(a / (2 * Real.sqrt 3)) * |x|)
  have he (a : ℝ) : Phi a = ∫ x, g a x := by
    rw [Phi, integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  have hi : Integrable (g b) := by
    refine (integrable_gaussianPDFReal 0 1).mono' (by unfold g; fun_prop) ?_
    refine Eventually.of_forall fun x => ?_
    have hn := gaussianPDFReal_nonneg 0 1 x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hn (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg x)))
  rw [he, he, div_eq_inv_mul]
  have hs := Measure.integral_comp_mul_left (g 1) b
  rw [abs_of_pos (inv_pos.mpr hp), smul_eq_mul] at hs
  rw [← hs]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
    hi (Eventually.of_forall fun x => ?_)
  have hh : gaussianPDFReal 0 1 (b*x) ≤ gaussianPDFReal 0 1 x := by
    have hx : x ^ 2 ≤ (b*x) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb)
    simp only [gaussianPDFReal, sub_zero]
    gcongr
  dsimp only [g]
  rw [abs_mul, abs_of_pos hp, show -(1 / (2 * Real.sqrt 3)) * (b * |x|) =
      -(b / (2 * Real.sqrt 3)) * |x| by ring]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

/-- Large-b comparison after the dimension limit has been taken. -/
theorem eventually_strict : ∀ᶠ b : ℝ in atTop, Psi b < Phi b := by
  let c := -Real.log (Phi 1) / 2
  have hc : 0 < c := div_pos (neg_pos.mpr
    (Real.log_neg (phi_pos zero_le_one) (phi_lt_one one_pos))) zero_lt_two
  have hr : (0 : ℝ) < 2/3 := by norm_num
  have ht : Tendsto (fun b : ℝ => (Real.log b - Real.log (Phi 1)) / b ^ (2/3 : ℝ))
      atTop (𝓝 0) := by
    simp_rw [sub_div]
    simpa using (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.sub
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr) :
        Tendsto (fun b : ℝ => Real.log (Phi 1) / b ^ (2/3 : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds hc)] with b hb h
  have hb' : 0 < b := by linarith
  have hp := phi_pos zero_le_one
  have hl : c * b ^ (2/3 : ℝ) ≤ -Real.log (Psi b) := (log_bounds hb).1
  have hs := (div_lt_iff₀ (by positivity : 0 < b ^ (2/3 : ℝ))).mp h
  refine lt_of_lt_of_le ?_ (phi_lower hb)
  apply (Real.log_lt_log_iff (Psi_pos hb') (div_pos hp hb')).mp
  rw [Real.log_div hp.ne' hb'.ne']
  linarith

end Envelope
end Diagonal

