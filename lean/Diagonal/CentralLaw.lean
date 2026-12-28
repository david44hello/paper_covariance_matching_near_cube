-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CentralRegularity
public import Diagonal.OneDim

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof

variable {q : ℝ → ℝ → ℝ} {r b : ℝ}

def rescaled (q : ℝ → ℝ → ℝ) (r : ℝ) :=
  OneDim.I.indicator (fun t => ((1-r)/innerMass q r) * marginal q ((1-r)*t))

theorem mem_core_scaled (hb : 0 < b) (x : ℝ) :
    b*x ∈ core b ↔ x ∈ OneDim.I := by
  change (-b ≤ b*x ∧ b*x ≤ b) ↔ (-1 ≤ x ∧ x ≤ 1)
  rw [show -b = b*(-1) by ring, mul_le_mul_iff_right₀ hb]
  exact and_congr Iff.rfl (by simpa only [mul_one] using
    (show b*x ≤ b*1 ↔ x ≤ 1 from mul_le_mul_iff_right₀ hb))

theorem scale_core (hb : 0 < b) (F : ℝ → ℝ) :
    (∫ t in OneDim.I, F (b*t)) = b⁻¹ * ∫ x in core b, F x := by
  have h := Measure.integral_comp_mul_left ((core b).indicator F) b
  rw [abs_of_pos (inv_pos.mpr hb),smul_eq_mul,integral_indicator (show MeasurableSet (core b) from measurableSet_Icc)] at h
  refine Eq.trans ?_ h
  rw [← integral_indicator (show MeasurableSet OneDim.I from measurableSet_Icc)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [indicator,mem_core_scaled hb])

theorem rescaled_moment (hb : 0 < 1-r) (k : ℕ) :
    (∫ t, t^k * rescaled q r t) =
      (∫ x in core (1-r), x^k * marginal q x) / ((1-r)^k * innerMass q r) := by
  let b := 1-r
  let M := innerMass q r
  have h : (fun t => t^k * rescaled q r t) =
      OneDim.I.indicator (fun t => (b/M/b^k) * ((b*t)^k * marginal q (b*t))) := by
    ext t
    by_cases ht : t ∈ OneDim.I
    · rw [rescaled,indicator_of_mem ht,indicator_of_mem ht]
      change _ = ((1-r)/M/(1-r)^k)*(((1-r)*t)^k*marginal q ((1-r)*t))
      rw [mul_pow, mul_assoc ((1-r)^k), ← mul_assoc ((1-r)/M/(1-r)^k),
        div_mul_cancel₀ _ (pow_ne_zero k hb.ne')]
      unfold M
      ring
    · simp [rescaled,ht]
  rw [h,integral_indicator measurableSet_Icc,integral_const_mul]
  have ht := scale_core hb (fun x => x^k * marginal q x)
  change (b/M/b^k)*(∫ t in OneDim.I, (b*t)^k*marginal q (b*t)) = _
  rw [show b = 1-r from rfl,ht]
  unfold M
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem rescaled_law (hs : MarginalShape (marginal q)) (hb : 0 < 1-r)
    (hm : 0 < innerMass q r) : OneDim.Law (rescaled q r) := by
  let c := (1-r)/innerMass q r
  have hc : 0 < c := div_pos hb hm
  refine ⟨fun x => indicator_nonneg (fun t _ => mul_nonneg hc.le (hs.nonneg _)) _,
    ?_,fun x hx => indicator_of_notMem hx _, ?_⟩
  · have he := rescaled_moment (q := q) hb 0
    simp only [pow_zero,one_mul] at he
    exact he.trans (div_self hm.ne')
  have hiff (x : ℝ) : 0 < rescaled q r x ↔ x ∈ OneDim.I ∧ 0 < marginal q ((1-r)*x) := by
    by_cases hx : x ∈ OneDim.I
    · rw [rescaled,indicator_of_mem hx,mul_pos_iff_of_pos_left hc,and_iff_right hx]
    simp [rescaled,hx]
  have hlin (a b x y : ℝ) : (1-r)*(a • x + b • y) =
      a • ((1-r)*x) + b • ((1-r)*y) := by simp only [smul_eq_mul]; ring
  have hcv : Convex ℝ {x | 0 < rescaled q r x} := by
    intro x hx y hy a b ha hb' hab
    obtain ⟨hxi,hx'⟩ := (hiff x).mp hx
    obtain ⟨hyi,hy'⟩ := (hiff y).mp hy
    apply (hiff _).mpr
    refine ⟨convex_Icc _ _ hxi hyi ha hb' hab, ?_⟩
    rw [hlin]
    exact hs.concave.1 hx' hy' ha hb' hab
  refine ⟨hcv,?_⟩
  intro x hx y hy a b ha hb' hab
  obtain ⟨hxi,hx'⟩ := (hiff x).mp hx
  obtain ⟨hyi,hy'⟩ := (hiff y).mp hy
  obtain ⟨hzi,hz'⟩ := (hiff _).mp (hcv hx hy ha hb' hab)
  have h := hs.concave.2 hx' hy' ha hb' hab
  dsimp only
  unfold rescaled
  rw [indicator_of_mem hxi, indicator_of_mem hyi,
    indicator_of_mem hzi, Real.log_mul hc.ne' hx'.ne', Real.log_mul hc.ne' hy'.ne',
    Real.log_mul hc.ne' hz'.ne', hlin]
  simp only [smul_eq_mul] at h ⊢
  linarith only [h,congrArg (fun z => z * Real.log ((1-r)/innerMass q r)) hab]

theorem normalized_moments (q : ℝ → ℝ → ℝ) (hr : r < 1) :
    (∫ t, t * rescaled q r t) = innerMean q r ∧
    1 - 3*((∫ t, t^2 * rescaled q r t) - innerMean q r ^ 2) = innerDeficit q r := by
  constructor
  · simpa only [pow_one, innerMean] using rescaled_moment (q := q) (sub_pos.mpr hr) 1
  rw [rescaled_moment (sub_pos.mpr hr),innerDeficit]

theorem inner_variance (hs : MarginalShape (marginal q)) (hr : r < 1)
    (hm : 0 < innerMass q r) :
    innerMean q r ^ 2 ≤ innerDeficit q r := by
  obtain ⟨h1,h2⟩ := normalized_moments q hr
  have h := (rescaled_law hs (sub_pos.mpr hr) hm).variance
  rw [h1] at h
  linarith only [h,h2]

end PeakProof
end Diagonal
