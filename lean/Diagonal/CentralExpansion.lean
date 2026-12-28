-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CentralLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof

variable {g : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {d r b p : ℝ}

def osc (g : ℝ → ℝ) (x : ℝ) := (2 * g x - 1)^2

theorem scalar_L2 (h : Affinity.Expansion g 400000000 d) (hd : d ≤ 1/10^16) :
    (∫ x in OneDim.I, osc g x) ≤ 68*400000000*d := by
  let F : Density (0+1) := fun x => g (x 0)
  have hm : Affinity.marginal F 0 = g := by
    funext t
    have hvol : (volume : Measure (V 0)).real univ = 1 := by
      have he : Q 0 = univ := by ext x; simp [Q]
      simpa only [he, pow_zero] using volume_Q 0
    simp only [Affinity.marginal, Affinity.sectionAt, F, Fin.insertNth_apply_same,
      integral_const, hvol, one_smul]
  have h' : Affinity.Expansion (Affinity.marginal F 0) 400000000 d := hm.symm ▸ h
  have hs := h'.variance (by linarith)
  have he : (fun t => Affinity.line t * (2*g t-1)^2) =
      OneDim.I.indicator (fun t => (1/2:ℝ) * osc g t) := by
    ext t
    simp [Affinity.line, OneDim.I, indicator, abs_le, osc, ite_mul]
  unfold Affinity.vMarg Affinity.shift at hs
  rw [hm,he,integral_indicator measurableSet_Icc,integral_const_mul] at hs
  linarith only [hs]

theorem scalar_max (h : Affinity.Expansion g 400000000 d) (hd : d ≤ 1/10^16)
    {x : ℝ} (hx : |x| < 1) : 2 * g x ≤ 3 := by
  have hh : |h.h| ≤ 1/2 := by linarith [h.height]
  have hs : |h.slope| ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith [h.tilt]
  have hm := mul_le_of_le_one_right (abs_nonneg h.slope) hx.le
  have hp : h.h + h.slope * x ≤ 1 := by
    have h' := le_abs_self (h.slope * x)
    rw [abs_mul] at h'
    linarith [le_abs_self h.h]
  rw [h.formula x hx]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (sub_le_self _ (h.bounds x hx).1)).trans ((Real.exp_le_exp.mpr hp).trans Real.exp_one_lt_three.le)

theorem inner_expansion (hs : MarginalShape (marginal q)) (hr : r < 1)
    (hm : 0 < innerMass q r) (hd : 2 * innerDeficit q r ≤ 1 / 10^16) :
    Nonempty (Affinity.Expansion (rescaled q r) 400000000 (2 * innerDeficit q r)) := by
  obtain ⟨h1,h2⟩ := normalized_moments q hr
  apply (rescaled_law hs (sub_pos.mpr hr) hm).expansion hd
  rw [h1]
  linarith [inner_variance hs hr hm]

theorem scaled_ae (hb : 0 < b) : ∀ᵐ x ∂volume.restrict (core b), |x/b| < 1 := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (core b) from measurableSet_Icc),
    ae_restrict_of_ae (volume.ae_ne b), ae_restrict_of_ae (volume.ae_ne (-b))]
      with x hx hx1 hx2
  rw [abs_div, abs_of_pos hb, div_lt_one hb, abs_lt]
  exact ⟨lt_of_le_of_ne hx.1 hx2.symm,lt_of_le_of_ne hx.2 hx1⟩

theorem rescaled_identity (hb : 0 < 1-r) (hm : 0 < innerMass q r)
    {x : ℝ} (hx : |x/(1-r)| < 1) :
    marginal q x = innerMass q r / (2 * (1-r)) * (2 * rescaled q r (x/(1-r))) := by
  rw [rescaled, indicator_of_mem (show x/(1-r) ∈ OneDim.I from abs_le.mp hx.le),
    mul_div_cancel₀ _ hb.ne']
  field_simp

theorem osc_scaled (hl : OneDim.Law g) (h : Affinity.Expansion g 400000000 d)
    (hd : d ≤ 1/10^16) (hb : 0 < b) (hb' : b ≤ 1) :
    IntegrableOn (fun u => osc g (u/b)) (core b) ∧
    (∫ u in core b, osc g (u/b)) ≤ 68*400000000*d := by
  have hc : Integrable g := Integrable.of_integral_ne_zero (by rw [hl.mass]; exact one_ne_zero)
  have hi : IntegrableOn (fun u => osc g (u/b)) (core b) := by
    have hh : IntegrableOn (fun _ => (4:ℝ)) (core b) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hv := (hc.comp_div hb.ne').aestronglyMeasurable
    apply hh.mono'
    · exact ((show Continuous (fun v : ℝ => (2*v-1)^2) by fun_prop).comp_aestronglyMeasurable hv)
        |>.mono_measure Measure.restrict_le_self
    filter_upwards [scaled_ae hb] with u hu
    rw [osc, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [scalar_max h hd hu, hl.nn (u/b)]
  refine ⟨hi, ?_⟩
  have he := scale_core hb (fun u => osc g (u/b))
  simp only [mul_div_cancel_left₀ _ hb.ne'] at he
  rw [← mul_inv_cancel_left₀ hb.ne' (∫ u in core b, osc g (u/b)), ← he]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hb').trans (scalar_L2 h hd)

end PeakProof
end Diagonal
