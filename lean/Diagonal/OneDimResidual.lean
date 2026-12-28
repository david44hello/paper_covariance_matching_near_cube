-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimSupport
public import Diagonal.OneDimProjection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real Affinity
variable {p : ℝ → ℝ} {d s : ℝ}

lemma line_nn (x : ℝ) : 0 ≤ line x := by unfold line; split <;> norm_num

namespace Support
lemma int_residual (h : Support p d s) : Integrable (fun x => line x * residual p s x) := by
  have hc : Continuous (envelope p s) := by unfold envelope; fun_prop
  have hp := h.int.aestronglyMeasurable
  have he := hc.aestronglyMeasurable (μ := (volume : Measure ℝ))
  refine line_integrable.mono' (line_integrable.aestronglyMeasurable.mul ?_) ?_
  · unfold residual
    exact aestronglyMeasurable_const.sub ((aemeasurable_const.mul hp.aemeasurable).div he.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (line_nn x) (h.range_residual x).1)]
  exact mul_le_of_le_one_right (line_nn _) (h.range_residual _).2

lemma envelope_mass (p : ℝ → ℝ) (s : ℝ) :
    Integrable (fun x => line x * envelope p s x) ∧
    (∫ x, line x * envelope p s x) = (exp (q p s 0) / 2) * M s := by
  have he : (fun x => line x * envelope p s x) =
      I.indicator (fun x => (exp (q p s 0) / 2) * exp (s*x)) := by
    funext x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,line, ite_eq_left (abs_le.mpr hx),envelope,exp_add]
      ring
    rw [indicator_of_notMem hx, line, ite_eq_right (show ¬ |x| ≤ 1 from fun hh => hx (abs_le.mp hh)),zero_mul]
  rw [he,integral_indicator measurableSet_Icc,integral_const_mul]
  exact ⟨IntegrableOn.integrable_indicator ((int_exp s).const_mul _) measurableSet_Icc,rfl⟩

lemma mean_residual (h : Support p d s) :
    (∫ x, line x * residual p s x) ≤ 200000000*d := by
  obtain ⟨hi,he⟩ := envelope_mass p s
  have hb : exp (q p s 0) ≤ 1 + 36000000*d := by
    have hh := abs_exp_sub_one_le (show |q p s 0| ≤ 1 by linarith [h.height,h.small])
    linarith only [h.height,(abs_le.mp hh).2]
  have hm : M s ≤ 2+80*d := by
    linarith only [(M_bounds (show |s| ≤ 1 by linarith [h.slope])).2,h.tilt_sq]
  have hmass : (exp (q p s 0) / 2) * M s ≤ 1 + 100000000*d := by
    have h₁ := mul_le_mul_of_nonneg_right hb (M_pos s).le
    have h₂ : M s ≤ 3 := by linarith only [hm,h.small]
    linarith only [h₁,hm,h.nonneg,mul_le_mul_of_nonneg_left h₂ h.nonneg]
  have hle : ∀ x, line x * residual p s x ≤ 2 * (line x * envelope p s x - p x) := by
    intro x
    by_cases hx : x ∈ I
    · rw [line, ite_eq_left (abs_le.mpr hx)]
      have hf : 2*p x = envelope p s x * (1-residual p s x) := formula p s x
      linarith only [hf,mul_le_mul_of_nonneg_right (h.lower x hx) (h.range_residual x).1]
    rw [line,ite_eq_right (show ¬ |x| ≤ 1 from fun hh => hx (abs_le.mp hh)),h.off x hx]
    simp
  have h₁ := integral_mono h.int_residual ((hi.sub' h.int).const_mul 2) hle
  rw [integral_const_mul,integral_sub hi h.int,he,h.mass] at h₁
  linarith only [h₁,hmass]

lemma endpoint_residual (h : Support p d s) (x : ℝ) (hx : |x| < 1) :
    residual p s x * (1-|x|) ≤ 400000000*d := by
  suffices hJ : ∃ a b : ℝ, b-a = 1-|x| ∧
      ∀ y ∈ Icc a b, y ∈ I ∧ (x ∈ Icc 0 y ∨ x ∈ Icc y 0) by
    obtain ⟨a,b,he,hJ⟩ := hJ
    have hi : IntegrableOn (fun _ : ℝ => 1/2 * residual p s x) (Icc a b) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hm := setIntegral_mono_on hi h.int_residual.integrableOn measurableSet_Icc (by
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := hJ y hy
      rw [line, ite_eq_left (abs_le.mpr hy₁)]
      exact mul_le_mul_of_nonneg_left (h.monotone_residual hy₂) (by norm_num))
    have hb := hm.trans (setIntegral_le_integral h.int_residual
      (Eventually.of_forall (fun y => mul_nonneg (line_nn y) (h.range_residual y).1)))
    rw [setIntegral_const,smul_eq_mul,Measure.real,volume_Icc,he,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le)] at hb
    linarith only [hb,h.mean_residual]
  rcases le_total 0 x with hh|hh
  · refine ⟨x,1,by rw [abs_of_nonneg hh],fun y hy => ?_⟩
    exact ⟨⟨by linarith [hy.1],hy.2⟩,Or.inl ⟨hh,hy.1⟩⟩
  refine ⟨-1,x,by rw [abs_of_nonpos hh]; ring,fun y hy => ?_⟩
  exact ⟨⟨hy.1,by linarith [hy.2]⟩,Or.inr ⟨hy.2,hh⟩⟩

end Support
end Diagonal.OneDim
