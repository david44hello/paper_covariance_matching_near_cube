-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearContact
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Linear

variable {n : ℕ} {f : Density n}

/-! Supporting the logarithm at the origin in §7. -/

/-- The symmetric overlap of the positive set has positive volume by the
L¹ estimate. Its convexity and symmetry then put zero in its interior. -/
lemma support_origin (hf : IsLaw f) (hl : L1 (fun x => f x - cube n x) ≤ 1/4) :
    (0 : V n) ∈ interior {x | 0 < f x} := by
  let S := {x | 0 < f x}
  let A := {x | x ∈ S ∧ -x ∈ S}
  have hA : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    exact ⟨hf.concave.1 hx.1 hy.1 ha hb hab, by
      rw [neg_add, ← smul_neg, ← smul_neg]
      exact hf.concave.1 hx.2 hy.2 ha hb hab⟩
  have hint : (interior A).Nonempty := by
    by_contra hempty
    have hnull := hA.addHaar_frontier (volume : Measure (V n))
    have hae : ∀ᵐ x ∂volume, x ∉ frontier A := ae_iff.mpr (by simpa using hnull)
    let g := fun x => |f x - cube n x|
    have hi : Integrable g := (hf.integrable.sub (cube_isLaw n).integrable).abs
    have hn : Integrable (fun x => g (-x)) := hi.comp_neg
    have hh : (∫ x, cube n x) ≤ ∫ x, g x + g (-x) := by
      apply integral_mono_ae (cube_isLaw n).integrable (hi.add hn)
      filter_upwards [hae] with x hx
      have ha : x ∉ A := fun h => hx ⟨subset_closure h, fun h' => hempty ⟨x,h'⟩⟩
      by_cases hq : x ∈ Q n
      · have hq' : -x ∈ Q n := by intro i; simpa using hq i
        have he : cube n (-x) = cube n x := by rw [cube_eq_on hq', cube_eq_on hq]
        change cube n x ≤ |f x - cube n x| + |f (-x) - cube n (-x)|
        rw [he]
        by_cases hp : 0 < f x
        · have hm : f (-x) ≤ 0 := le_of_not_gt fun h => ha ⟨hp,h⟩
          linarith [neg_le_abs (f (-x) - cube n x), abs_nonneg (f x - cube n x)]
        · linarith [neg_le_abs (f x - cube n x), abs_nonneg (f (-x) - cube n x)]
      · rw [cube_off n x hq]
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [(cube_isLaw n).mass, integral_add hi hn, integral_neg_eq_self] at hh
    change (∫ x, g x) ≤ 1/4 at hl
    linarith
  obtain ⟨x,hx⟩ := hint
  have hy : -x ∈ interior A := by
    apply mem_interior_iff_mem_nhds.mpr
    have h : Tendsto (fun y : V n => -y) (𝓝 (-x)) (𝓝 x) := by
      simpa using (continuous_neg.tendsto (-x))
    filter_upwards [h.eventually (mem_interior_iff_mem_nhds.mp hx)] with y hy
    exact ⟨by simpa using hy.2, hy.1⟩
  have hz := hA.interior hx hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply interior_mono (show A ⊆ S from fun _ h => h.1)
  simpa using hz

lemma log_kernel_eq (t : ℝ) (v x : V n) :
    Real.log (kernel t v x) = -t + dot v x - Real.log (2^n : ℝ) := by
  rw [kernel, factor, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_inv, sub_eq_add_neg]

lemma log_start_eq (h0 : 0 < f 0) :
    -start f - Real.log (2^n : ℝ) = Real.log (f 0) := by
  rw [start, neg_neg, Real.log_mul h0.ne' (by positivity), add_sub_cancel_right]

/-- Coordinate form of a functional on the hypograph space. -/
lemma split_linear (L : (V n × ℝ) →L[ℝ] ℝ) (x : V n) (a : ℝ) :
    L (x,a) = (∑ i, L (Pi.single i 1, 0) * x i) + a * L (0,1) := by
  let M := L.toLinearMap.comp (LinearMap.inl ℝ (V n) ℝ)
  have he : x = ∑ i, x i • (Pi.single i 1 : V n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h₁ : L (x,0) = ∑ i, L (Pi.single i 1, 0) * x i := by
    change M x = _
    calc
      _ = M (∑ i, x i • (Pi.single i 1 : V n)) := congrArg M he
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have h₂ : (x,a) = (x,0) + a • ((0,1) : V n × ℝ) := by simp
  rw [h₂, map_add, map_smul, smul_eq_mul, h₁]

/-- Separate the interior of the hypograph from the graph point above zero.
The strictly lower point on its vertical line forces a positive coefficient
on the last coordinate. -/
lemma log_separator (hf : IsLaw f) (hint : (0 : V n) ∈ interior {x | 0 < f x}) :
    ∃ L : (V n × ℝ) →L[ℝ] ℝ, 0 < L (0,1) ∧
      ∀ x, 0 < f x → L (x, Real.log (f x)) ≤ L (0, Real.log (f 0)) := by
  let g := fun x => Real.log (f x)
  let H := {p : V n × ℝ | 0 < f p.1 ∧ p.2 ≤ g p.1}
  have hconv : Convex ℝ H := hf.concave.convex_hypograph
  have hlow : ((0 : V n),g 0 - 1) ∈ interior H := by
    have hg : ContinuousAt g 0 := hf.concave.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hint)
    have hv : ContinuousAt (fun p : V n × ℝ => g p.1) (0,g 0 - 1) :=
      hg.tendsto.comp (continuous_fst.tendsto ((0 : V n),g 0 - 1))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hint),
      continuous_snd.continuousAt.eventually_lt hv (sub_lt_self _ zero_lt_one)] with p hp hlt
    exact ⟨hp,hlt.le⟩
  have hout : ((0 : V n),g 0) ∉ interior H := by
    intro hh
    have ht : Tendsto (fun r : ℝ => ((0 : V n),r)) (𝓝[>] (g 0)) (𝓝 (0,g 0)) :=
      (continuous_const.prodMk continuous_id).continuousWithinAt
    obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hh))).exists
    exact (not_le.mpr hr) hr'.2
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hout
  refine ⟨L, ?_, ?_⟩
  · have h := hL _ hlow
    rw [split_linear, split_linear L 0 (g 0)] at h
    linarith
  · intro x hx
    have hclosed : IsClosed {p | L p ≤ L (0,g 0)} :=
      isClosed_le L.continuous continuous_const
    have hsub : interior H ⊆ {p | L p ≤ L (0,g 0)} := fun p hp => (hL p hp).le
    apply closure_minimal hsub hclosed
    let p : V n × ℝ := (x,Real.log (f x))
    let q : V n × ℝ := (0,g 0 - 1)
    have ht : Tendsto (fun a : ℝ => a • q + (1-a) • p) (𝓝[>] 0) (𝓝 p) := by
      have hc : Continuous (fun a : ℝ => a • q + (1-a) • p) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply mem_closure_of_tendsto ht
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with a ha ha'
    exact hconv.combo_interior_self_mem_interior hlow (show p ∈ H from ⟨hx,le_rfl⟩)
      ha (sub_nonneg.mpr ha'.le) (by ring)

lemma supporting_slope (hf : IsLaw f) (h0 : 0 < f 0)
    (hint : (0 : V n) ∈ interior {x | 0 < f x}) :
    ∃ v, ∀ x, f x ≤ kernel (start f) v x := by
  obtain ⟨L,hpos,hL⟩ := log_separator hf hint
  let v : V n := fun i => -L (Pi.single i 1,0) / L (0,1)
  refine ⟨v, fun x => ?_⟩
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · exact hx.ge.trans (kernel_pos _ _ _).le
  apply (Real.log_le_log_iff hx (kernel_pos _ _ _)).mp
  rw [log_kernel_eq, add_sub_right_comm, log_start_eq h0]
  have h := hL x hx
  rw [split_linear, split_linear L 0 (Real.log (f 0))] at h
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
  have hd : dot v x * L (0,1) = -(∑ i, L (Pi.single i 1,0) * x i) := by
    rw [dot, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold v
    field_simp
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith

/-- Every fixed candidate is strictly active in a neighborhood of zero. -/
lemma active_near_origin (hf : IsLaw f) (h0 : 0 < f 0)
    (hint : (0 : V n) ∈ interior {x | 0 < f x})
    {t : ℝ} (ht : start f < t) (v : V n) :
    ∀ᶠ x in 𝓝 (0 : V n), kernel t v x < f x := by
  have hlog := hf.concave.continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hint)
  have hf' : ContinuousAt f 0 := by
    apply ContinuousAt.congr_of_eventuallyEq (Real.continuous_exp.continuousAt.comp hlog)
    filter_upwards [mem_interior_iff_mem_nhds.mp hint] with x hx
    exact (Real.exp_log hx).symm
  have hk : kernel t v 0 < f 0 := by
    apply (Real.log_lt_log_iff (kernel_pos _ _ _) h0).mp
    rw [log_kernel_eq, show dot v 0 = 0 by simp [dot]]
    linarith [log_start_eq h0]
  exact ((kernel_cont t v).continuousAt.eventually_lt hf' hk)

/-- The negative half of every nonzero linear form meets every neighborhood
of the origin in a set with nonempty interior. -/
lemma positive_on_half (v : V n) (hv : v ≠ 0) {g : Density n}
    (hi : Integrable g) (hn : ∀ x, 0 ≤ g x)
    (hp : ∀ᶠ x in 𝓝 (0 : V n), dot v x < 0 → 0 < g x) :
    0 < ∫ x, g x := by
  have hdot : 0 < dot v v := by
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi'⟩
  have ht : Tendsto (fun a : ℝ => a • v) (𝓝[<] 0) (𝓝 (0 : V n)) := by
    have hc : Continuous (fun a : ℝ => a • v) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Iio 0)).tendsto
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually hp.eventually_nhds)).exists
  have hd : dot v (a • v) < 0 := by
    rw [dot_smul]
    exact mul_neg_of_neg_of_pos ha hdot
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  apply Measure.measure_pos_of_nonempty_interior
  refine ⟨a • v, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ha', (dot_cont v).continuousAt.eventually (gt_mem_nhds hd)] with x hx hx'
  exact (hx hx').ne'

end Linear
end Diagonal

