-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.SlopeExistBound
public import Diagonal.SlopeExistUnique
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Linear

variable {n : ℕ} {f : Density n}

/-! Existence and continuity in the level parameter. -/

/-- Minimize on the closed ball containing the sublevel set of zero. -/
lemma exists_objective_min (hi : ∀ t v, Integrable (loss f t v))
    {t c : ℝ} (hc : 0 < c) (hb : ∀ v, c * ‖v‖ ≤ objective f t v + 1) :
    ∃ u, ∀ v, objective f t u ≤ objective f t v := by
  let K := Metric.closedBall (0 : V n) ((objective f t 0 + 1) / c)
  have hsub (v : V n) (hv : objective f t v ≤ objective f t 0) : v ∈ K := by
    unfold K
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hc).mpr ((hb v).trans (by linarith))
  have hzero := hsub 0 le_rfl
  have hcont : Continuous (objective f t) :=
    (objective_continuous hi).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,_,hu⟩ := (show IsCompact K from isCompact_closedBall _ _).exists_isMinOn
    ⟨0,hzero⟩ hcont.continuousOn
  refine ⟨u, fun v => ?_⟩
  rcases le_total (objective f t v) (objective f t 0) with hv|hv
  · exact hu (hsub v hv)
  · exact (hu hzero).trans hv

/-- Near a fixed level, all minimizers lie in a common compact ball.
On the part outside any given neighborhood of the unique minimum,
strict comparison with that minimum persists by the tube lemma. -/
lemma continuous_minimizers (hi : ∀ t v, Integrable (loss f t v))
    {c : ℝ} (hc : 0 < c) (hb : ∀ t, start f ≤ t → ∀ v, c * ‖v‖ ≤ objective f t v + 1)
    (Vt : ℝ → V n)
    (hm : ∀ t, start f < t → ∀ v, objective f t (Vt t) ≤ objective f t v)
    (hu : ∀ t, start f < t → ∀ v, (∀ u, objective f t v ≤ objective f t u) → v = Vt t) :
    ContinuousOn Vt (Ioi (start f)) := by
  intro t ht
  change start f < t at ht
  change Tendsto Vt (𝓝[Ioi (start f)] t) (𝓝 (Vt t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := fun s => (objective f s 0 + 1) / c
  have hj := objective_continuous hi
  have hcont (v : V n) : Continuous (fun s => objective f s v) :=
    hj.comp (continuous_id.prodMk continuous_const)
  have hr : Continuous R := ((hcont 0).add continuous_const).div_const c
  let K := Metric.closedBall (0 : V n) (R t + 1) ∩ (Metric.ball (Vt t) ε)ᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
  let D := {p : ℝ × V n | objective f p.1 (Vt t) < objective f p.1 p.2}
  have hd : IsOpen D := isOpen_lt ((hcont (Vt t)).comp continuous_fst) hj
  have hsub : ({t} : Set ℝ) ×ˢ K ⊆ D := by
    rintro ⟨s,v⟩ ⟨hs,hv⟩
    obtain rfl : s = t := hs
    apply lt_of_le_of_ne (hm s ht v)
    intro he
    have heq := hu s ht v (fun u => he.ge.trans (hm s ht u))
    exact hv.2 (heq.symm ▸ Metric.mem_ball_self hε)
  obtain ⟨U,W,hU,_,htU,hKW,hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hk hd hsub
  have hR : ∀ᶠ s in 𝓝 t, R s < R t + 1 :=
    hr.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds (htU (mem_singleton t))),
    eventually_nhdsWithin_of_eventually_nhds hR] with s hs hsU hsR
  have hnorm : ‖Vt s‖ ≤ R s := by
    apply (le_div_iff₀' hc).mpr
    exact (hb s (show start f < s from hs).le (Vt s)).trans (by linarith [hm s hs 0])
  by_contra hfar
  have hK : Vt s ∈ K := by
    refine ⟨?_,hfar⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm.trans hsR.le
  have hlt : objective f s (Vt t) < objective f s (Vt s) :=
    hUW (show (s,Vt s) ∈ U ×ˢ W from ⟨hsU,hKW hK⟩)
  exact hlt.not_ge (hm s hs (Vt t))

/-- The one-sided variational existence step of §7, with no additional
geometric or probabilistic hypotheses. -/
theorem minimizer_existence : MinimizerExistence := by
  intro n hn f hf hc h0 hl
  have hint := support_origin hf hl
  obtain ⟨v,hv⟩ := supporting_slope hf h0 hint
  have hi := loss_int hf hc hv
  obtain ⟨c,hc',hb⟩ := objective_coercive hf hc h0 hint hi
  have hex (t : ℝ) (ht : start f < t) := exists_objective_min hi hc' (hb t ht.le)
  let Vt := fun t => if ht : start f < t then (hex t ht).choose else 0
  have hm (t : ℝ) (ht : start f < t) : ∀ w, objective f t (Vt t) ≤ objective f t w := by
    simp only [Vt, dite_eq_left ht]
    exact (hex t ht).choose_spec
  refine ⟨⟨v,hv⟩,Vt,continuous_minimizers hi hc' hb Vt hm ?_,hm⟩
  intro t ht u hu
  exact minimizer_unique hf hc h0 hint ht (hi t) hu (hm t ht)

end Linear
end Diagonal

