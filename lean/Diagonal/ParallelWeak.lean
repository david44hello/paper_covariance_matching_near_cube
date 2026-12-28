-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

/-! We express log-concavity of a probability by the convex-set inequality
with open sources and a closed target. Equivalently, one may test on
compact convex sources by outer approximation. -/
def LogConcave (P : Prob) : Prop :=
  ∀ A B C : Set Plane, IsOpen A → IsOpen B → IsClosed C →
    Convex ℝ A → Convex ℝ B → Convex ℝ C →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
    0 < (M P).real A → 0 < (M P).real B →
    Real.exp (a*Real.log ((M P).real A) + b*Real.log ((M P).real B)) ≤ (M P).real C

variable {P : Prob} {p : ℕ → Prob}

lemma event_lower (ht : Tendsto p atTop (𝓝 P)) {S : Set Plane} (ho : IsOpen S)
    {t : ℝ} (hn : 0 ≤ t) (h : t < (M P).real S) :
    ∀ᶠ n in atTop, t < (M (p n)).real S := by
  have h₁ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho
  have h₂ := (ENNReal.ofReal_lt_iff_lt_toReal hn (measure_ne_top (M P) S)).mpr h
  filter_upwards [eventually_lt_of_lt_liminf (h₂.trans_le h₁)] with n h'
  exact (ENNReal.ofReal_lt_iff_lt_toReal hn (measure_ne_top (M (p n)) S)).mp h'

lemma event_upper (ht : Tendsto p atTop (𝓝 P)) {S : Set Plane} (ho : IsClosed S)
    {t : ℝ} (h : (M P).real S < t) :
    ∀ᶠ n in atTop, (M (p n)).real S < t := by
  have h₁ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht ho
  have h₂ := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (M P) S)).mpr h
  filter_upwards [eventually_lt_of_limsup_lt (h₁.trans_lt h₂)] with n h'
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (M (p n)) S)).mp h'

lemma lc_limit (ht : Tendsto p atTop (𝓝 P)) (hc : ∀ n, Chords (p n)) :
    LogConcave P := by
  intro A B C ha hb hc' hA hB hC a b hu hv hab hm hp hq
  let X := (M P).real A
  let Y := (M P).real B
  have aux (u v : ℝ) (hu' : 0 < u) (hu'' : u < X) (hv' : 0 < v) (hv'' : v < Y) :
      Real.exp (a*Real.log u + b*Real.log v) ≤ (M P).real C := by
    by_contra! h
    obtain ⟨n,h₁,h₂,h₃⟩ := ((event_lower ht ha hu'.le hu'').and
      ((event_lower ht hb hv'.le hv'').and (event_upper ht hc' h))).exists
    have hs := hc n _ _ _ ha.measurableSet hb.measurableSet hc'.measurableSet
      hA hB hC a b hu hv hab hm (hu'.trans h₁) (hv'.trans h₂)
    exact (not_lt_of_ge ((Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (Real.log_le_log hu' h₁.le) hu)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hv' h₂.le) hv))).trans hs)) h₃
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have tx : Tendsto (fun r : ℝ => X-r) (𝓝[>] 0) (𝓝 X) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := X)).sub t
  have ty : Tendsto (fun r : ℝ => Y-r) (𝓝[>] 0) (𝓝 Y) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Y)).sub t
  apply le_of_tendsto ((Real.continuous_exp.tendsto _).comp (((tx.log hp.ne').const_mul a).add ((ty.log hq.ne').const_mul b)))
  filter_upwards [tx.eventually (lt_mem_nhds hp),ty.eventually (lt_mem_nhds hq),
    self_mem_nhdsWithin] with r hr hs ht'
  exact aux _ _ hr (sub_lt_self _ ht') hs (sub_lt_self _ ht')

lemma weak (ht : Tendsto p atTop (𝓝 P)) {g : Plane → ℝ} (hg : Continuous g)
    (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
    Tendsto (fun n => ∫ x, g x ∂M (p n)) atTop (𝓝 (∫ x, g x ∂M P)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg B (by simpa using hb))

end Diagonal.Parallel
