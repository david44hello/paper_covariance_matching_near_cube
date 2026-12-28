-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroUpper

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
namespace Endpoint
variable {a t : ℕ → ℝ} {A : Basis} {f : Family} (h : Endpoint a t A f)
include h

/-- The lower example works at every moderate rate tending to the zero scale. -/
theorem lower_escape {c : ℝ} (hc : 0 < c) (hr : LocalRows c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, bound 0 - ε ≤ leastEscape f 0 n := by
  intro ε hε
  obtain ⟨z,hz,hw⟩ := h.rows hc hr
  have hlim : Tendsto (fun n => (1-z n) * absoluteProjection (axis n) / 2 - z n)
      atTop (𝓝 (bound 0)) := by
    have ha := axis_limit
    unfold AxisLimit at ha
    simpa using (((hz.const_sub 1).mul ha).div_const 2).sub hz
  have hb : bound 0 ≤ 2 := by
    have hsq : 1 ≤ Real.sqrt (6 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    simp only [bound, ite_true]
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hw,h.regime.1,h.pos,eventually_gt_atTop 0,
    hlim.eventually_const_lt (sub_lt_self _ hε)] with n hn hl hp hn0 hval
  have hpos : 0 ≤ absoluteProjection (axis n) :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) ((cube_isLaw n).nonneg x)
  simp only [leastEscape,cost,ite_true]
  rw [le_div_iff₀ hp]
  let := hl.1.hasMatch
  apply le_ciInf
  intro O
  rcases le_total (∫ x in (O.val '' Q n)ᶜ, f n x) (2 * dimensionless f n) with he | he
  · obtain ⟨w, hw₁, hw₂⟩ := hn O.val O.property he
    have h1 := (mul_le_mul_of_nonneg_right hw₁ hpos).trans (Transition.projection_lower hn0 w)
    linarith only [h1,hw₂,mul_le_mul_of_nonneg_right hval.le hp.le]
  exact (mul_le_mul_of_nonneg_right (by linarith : bound 0 - ε ≤ 2) hp.le).trans he

theorem attainment {c : ℝ} (hc : 0 < c) (hr : LocalRows c) :
    attains 0 (distance f 0) ∧ attains 0 (leastEscape f 0) :=
  attainment_of_lower h.upper_distance (escape_le h.regime) (h.lower_escape hc hr)

end Endpoint

theorem moderate_of_local {c : ℝ} (hc : 0 < c) (hr : LocalRows c) : ZeroModerate := by
  intro a t A f ha hm hs h
  have he : Endpoint a t A f := ⟨ha,hm,h,dist_ratio hc hr ha h,hs⟩
  exact (he.attainment hc hr).2

theorem sharp_of_local {c : ℝ} (hc : 0 < c) (hr : LocalRows c) {b : ℝ} (hb : initial b) :
    ∃ f : Family, UniformSymmetric f ∧ Regime f b ∧ attains b (distance f b) ∧
      attains b (leastEscape f b) ∧ Tendsto (price f) atTop (𝓝 (4/5)) := by
  have hb' : 0 ≤ b := hb.elim (fun h => h.ge) (fun h => h.1.le)
  obtain ⟨hs,hm,hl⟩ := CapScale.rate_spec hb'
  obtain ⟨t,A,f,hf⟩ := make_family hs
  have hcap : CapAsymptotics := by
    intro a t A f ha h
    have h' := CapOrder.sharpness hc hr a t A f ha h
    exact ⟨h'.1,h'.2.1⟩
  obtain ⟨hreg,hu,hp⟩ := cap_rate hcap hb' hf
  refine ⟨f,hu,hreg,?_⟩
  rcases hb with rfl | h
  · have he : Endpoint _ _ _ _ := ⟨hs,hm,hf,dist_ratio hc hr hs hf,hl⟩
    have ha := he.attainment hc hr
    exact ⟨ha.1,ha.2,hp⟩
  have ho := proposition_14_1 _ t A f b hs h.1 hl hf
  refine ⟨?_,?_,hp⟩
  · unfold attains distance cost bound
    simpa only [ite_eq_right h.1.ne', sub_sub_cancel] using ho.2.1.const_sub 1
  · unfold attains leastEscape cost bound
    simp only [ite_eq_right h.1.ne']
    refine (ho.1.const_sub 1).congr' ?_
    filter_upwards [cap_symmetry hf] with n hn
    rw [survival_escape hn.1 hn.2.2,sub_sub_cancel]

end Diagonal.Transition.Crossing
