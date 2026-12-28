-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Cap

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof

theorem strip_depth (r : ℝ) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-r) r)) (hn : ∀ x ∈ Icc (-r) r, 0 ≤ g x)
    (hu : ∀ x ∈ Icc (-r) r, g x ≤ 1) :
    (∫ x in Icc (-r) r, g x) ^ 2 ≤
      8 * ∫ x in Icc (-r) r, (r - |x|) * g x := by
  let S := Icc (-r) r
  let D := ∫ x in S, g x
  let t := D / 4
  have hD : 0 ≤ D := setIntegral_nonneg measurableSet_Icc hn
  have ht : 0 ≤ t := by unfold t; positivity
  let band (a : ℝ) := (Icc a (a+t)).indicator (fun _ => t)
  have hI (a : ℝ) : Integrable (band a) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hN (a x : ℝ) : 0 ≤ band a x := indicator_nonneg (fun _ _ => ht) _
  have hB (a : ℝ) : (∫ x in S, band a x) ≤ t ^ 2 := by
    refine (setIntegral_le_integral (hI a) (ae_of_all _ (hN a))).trans_eq ?_
    unfold band
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hM : IntegrableOn (fun x => (r - |x|) * g x) S := by
    refine (hg.const_mul r).mono'
      ((continuous_const.sub continuous_id.abs).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mpr hx)) (hn x hx))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) (hn x hx)
  have hineq : ∀ x ∈ S, t * g x ≤ (r - |x|) * g x + band (-r) x + band (r-t) x := by
    intro x hx
    have hs := mul_nonneg (sub_nonneg.mpr (abs_le.mpr hx)) (hn x hx)
    have hs' := mul_le_of_le_one_right ht (hu x hx)
    by_cases h₁ : x ∈ Icc (-r) (-r+t)
    · have he : band (-r) x = t := indicator_of_mem h₁ _
      linarith [hN (r-t) x]
    by_cases h₂ : x ∈ Icc (r-t) (r-t+t)
    · have he : band (r-t) x = t := indicator_of_mem h₂ _
      linarith [hN (-r) x]
    have ha : t ≤ r - |x| := by
      have hl : -r + t < x := lt_of_not_ge (fun h => h₁ ⟨hx.1,h⟩)
      have hr' : x < r-t := lt_of_not_ge (fun h => h₂ ⟨h,by linarith [hx.2]⟩)
      rw [le_sub_comm, abs_le]
      constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_right ha (hn x hx), hN (-r) x, hN (r-t) x]
  have h := setIntegral_mono_on (hg.const_mul t)
    ((hM.add (hI (-r)).integrableOn).add (hI (r-t)).integrableOn) measurableSet_Icc hineq
  simp only [Pi.add_apply, integral_const_mul] at h
  have hsum : IntegrableOn (fun x => (r - |x|) * g x + band (-r) x) (Icc (-r) r) :=
    hM.add (hI (-r)).integrableOn
  rw [integral_add hsum (hI (r-t)).integrableOn,
    integral_add hM (hI (-r)).integrableOn] at h
  have h' := hB (-r)
  have h'' := hB (r-t)
  unfold t D S at h' h''
  unfold t D S at h
  linarith only [h,h',h'']

/-- A nonnegative function with concave logarithm on its positivity set
cannot dip below both endpoints of a chord. -/
theorem chord_min {q : ℝ → ℝ} (hn : ∀ x, 0 ≤ q x)
    (hc : ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)))
    {x y u : ℝ} (hx : x ≤ u) (hy : u ≤ y) :
    min (q x) (q y) ≤ q u := by
  rcases eq_or_lt_of_le (hx.trans hy) with he | he
  · have hu := le_antisymm hx (hy.trans_eq he.symm)
    rw [hu]
    exact min_le_left _ _
  rcases le_or_gt (min (q x) (q y)) 0 with h | h
  · exact h.trans (hn u)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  let a := (y-u) / (y-x)
  let b := (u-x) / (y-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr he.le)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr he.le)
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, div_eq_iff (by linarith : y-x ≠ 0)]
    ring
  have hu : a • x + b • y = u := by
    simp only [a,b,smul_eq_mul]
    field_simp
    ring
  have hpos : 0 < q u := hu ▸ hc.1 h1 h2 ha hb hab
  have hm := hc.2 h1 h2 ha hb hab
  rw [hu] at hm
  simp only [smul_eq_mul] at hm
  apply (Real.log_le_log_iff h hpos).mp
  calc
    _ = (a+b) * Real.log (min (q x) (q y)) := by rw [hab, one_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log h (min_le_left _ _)) ha)
        (mul_le_mul_of_nonneg_left (Real.log_le_log h (min_le_right _ _)) hb)).trans hm

end PeakProof
end Diagonal
