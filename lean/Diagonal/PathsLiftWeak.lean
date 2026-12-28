-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftSlopes
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

/-! Convergence on half-open intervals whose endpoints lie in a dense
set determines integrals of continuous tests on each such interval. -/

namespace Intervals

variable {l r x y z : ℝ} {T : Set ℝ} {μ : Measure ℝ} {ν : ℕ → Measure ℝ}
  [IsLocallyFiniteMeasure μ] [∀ j, IsLocallyFiniteMeasure (ν j)]

theorem finite (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (x y : ℝ) :
    μ (Ioc x y) < ∞ :=
  (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top

theorem add (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (hxy : x ≤ y) (hyz : y ≤ z) :
    μ.real (Ioc x z) = μ.real (Ioc x y) + μ.real (Ioc y z) := by
  rw [← Ioc_union_Ioc_eq_Ioc hxy hyz]
  exact measureReal_union (disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h'.1)
    measurableSet_Ioc (finite _ _ _).ne (finite _ _ _).ne

theorem split (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (hxy : x ≤ y) (hyz : y ≤ z)
    {F : ℝ → ℝ} (hc : Continuous F) :
    (∫ t in Ioc x z, F t ∂μ) = (∫ t in Ioc x y, F t ∂μ) + ∫ t in Ioc y z, F t ∂μ := by
  rw [← Ioc_union_Ioc_eq_Ioc hxy hyz]
  exact setIntegral_union (disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h'.1)
    measurableSet_Ioc (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem local_error (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {ε : ℝ}
    {F : ℝ → ℝ} (hc : Continuous F) (hF : ∀ t ∈ Ioc x y, |F t - F x| ≤ ε) :
    |(∫ t in Ioc x y, F t ∂μ) - μ.real (Ioc x y) * F x| ≤ ε * μ.real (Ioc x y) := by
  have hi : IntegrableOn F (Ioc x y) μ := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht : (∫ _t in Ioc x y, F x ∂μ) = μ.real (Ioc x y) * F x := by
    rw [setIntegral_const,smul_eq_mul]
  rw [← ht,← integral_sub hi (integrableOn_const (finite _ _ _).ne),← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (finite _ _ _)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hF t ht)

theorem error (hd : Dense T)
    (hm : ∀ x ∈ Icc l r, x ∈ T → ∀ y ∈ Icc l r, y ∈ T → x ≤ y →
      Tendsto (fun k => (ν k).real (Ioc x y)) atTop (𝓝 (μ.real (Ioc x y))))
    {F : ℝ → ℝ} (hc : Continuous F) {ε : ℝ} (he : 0 < ε)
    (hx : x ∈ Icc l r) (hxt : x ∈ T) (hy : y ∈ Icc l r) (hyt : y ∈ T) (hxy : x < y) :
    ∀ᶠ k in atTop, |(∫ t in Ioc x y, F t ∂ν k) - ∫ t in Ioc x y, F t ∂μ| ≤
      ε * ((ν k).real (Ioc x y) + μ.real (Ioc x y) + (y-x)) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=l) (b:=r)).uniformContinuousOn_of_continuous hc.continuousOn) ε he
  have hsmall {x : ℝ} (hx : x ∈ Icc l r) (hxt : x ∈ T)
      {z : ℝ} (hz : z ∈ Icc l r) (hzt : z ∈ T) (hxz : x < z) (hs : z-x < δ) :
      ∀ᶠ k in atTop, |(∫ t in Ioc x z, F t ∂ν k) - ∫ t in Ioc x z, F t ∂μ| ≤
        ε * ((ν k).real (Ioc x z) + μ.real (Ioc x z) + (z-x)) := by
    have hf (t) (ht : t ∈ Ioc x z) : |F t - F x| ≤ ε := by
      have ht' : t ∈ Icc l r := ⟨hx.1.trans ht.1.le,ht.2.trans hz.2⟩
      have hs' : dist t x < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        linarith [ht.2]
      simpa only [Real.dist_eq] using (hu t ht' x hx hs').le
    have he' := mul_pos he (sub_pos.mpr hxz)
    have hh := Metric.tendsto_nhds.mp ((hm x hx hxt z hz hzt hxz.le).mul_const (F x)) _ he'
    filter_upwards [hh] with k hk
    rw [Real.dist_eq] at hk
    have h1 := abs_le.mp (local_error (ν k) hc hf)
    have h2 := abs_le.mp (local_error μ hc hf)
    have h3 := abs_lt.mp hk
    rw [abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  obtain ⟨m,hm'⟩ := exists_nat_gt ((y-x)/(δ/4))
  have hm'' : y-x < (m:ℝ)*(δ/4) := (div_lt_iff₀ (by positivity)).mp hm'
  clear hm'
  induction m generalizing x with
  | zero => simp at hm''; linarith
  | succ m ih =>
    by_cases hδ' : y-x < δ
    · exact hsmall hx hxt hy hyt hxy hδ'
    obtain ⟨z,hzt,hz⟩ := hd.exists_between (show x+δ/4 < x+δ/2 by linarith)
    have hxz : x < z := by linarith [hz.1]
    have hzy : z < y := by linarith [hz.2]
    have hz' : z ∈ Icc l r := ⟨hx.1.trans hxz.le,hzy.le.trans hy.2⟩
    have h1 := hsmall hx hxt hz' hzt hxz (by linarith [hz.2])
    rw [Nat.cast_succ] at hm''
    have h2 := ih hz' hzt hzy (by linarith [hz.1])
    filter_upwards [h1,h2] with k hk hk'
    rw [split _ hxz.le hzy.le hc,split μ hxz.le hzy.le hc,
      add _ hxz.le hzy.le,add μ hxz.le hzy.le,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hk hk').trans (le_of_eq (by ring)))

theorem weak (hd : Dense T) (hlr : l < r) (hl : l ∈ T) (hr : r ∈ T)
    (hm : ∀ x ∈ Icc l r, x ∈ T → ∀ y ∈ Icc l r, y ∈ T → x ≤ y →
      Tendsto (fun k => (ν k).real (Ioc x y)) atTop (𝓝 (μ.real (Ioc x y))))
    {F : ℝ → ℝ} (hc : Continuous F) :
    Tendsto (fun k => ∫ t in Ioc l r, F t ∂ν k) atTop (𝓝 (∫ t in Ioc l r, F t ∂μ)) := by
  have hl' : l ∈ Icc l r := ⟨le_rfl,hlr.le⟩
  have hr' : r ∈ Icc l r := ⟨hlr.le,le_rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := μ.real (Ioc l r)
  let A := M+1+M+(r-l)
  have ha : 0 < A := by
    have : 0 ≤ M := ENNReal.toReal_nonneg
    unfold A
    linarith
  have hm' := (hm _ hl' hl _ hr' hr hlr.le).eventually (gt_mem_nhds (show M < M+1 by linarith))
  have he' := div_pos he ha
  filter_upwards [hm',error hd hm hc he' hl' hl hr' hr hlr] with k hk hk'
  rw [Real.dist_eq]
  refine hk'.trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ ha]
  exact mul_lt_mul_of_pos_left (by change (ν k).real _ + M + _ < M+1+M+_; linarith) he

end Intervals
end Diagonal.Paths.Lifting
