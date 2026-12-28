-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroModerate
public import Diagonal.CrossingZeroLocal

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

/-! Sharpness in §15 at the zero endpoint, including arbitrary moderate
rates. The local variation comparison is proved in CrossingZeroLocal. -/

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} {b : ℝ}

theorem zero_rows : ZeroRows := by
  obtain ⟨c,hc,hr⟩ := Local.exists_local_rows
  exact zero_rows_of_local hc hr

theorem zero_lower (h : TwoCapFamily (CapScale.rate 0) t A f) (hf : Regime f 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, bound 0 - ε ≤ leastEscape f 0 n :=
  Transition.zero_lower zero_rows axis_limit h hf

/-- Both normalized errors converge for every moderate zero-scale cap family.
The whitening and cutting levels are those supplied in TwoCapFamily. -/
theorem zero_attainment (ha : Transition.small a) (hm : moderate a)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 0)) (h : TwoCapFamily a t A f) :
    Regime f 0 ∧ attains 0 (distance f 0) ∧ attains 0 (leastEscape f 0) := by
  obtain ⟨c,hc,hr⟩ := Local.exists_local_rows
  have he : Endpoint a t A f := ⟨ha,hm,h,CapOrder.dist_ratio hc hr ha h,hs⟩
  exact ⟨he.regime,he.attainment hc hr⟩

theorem zero_moderate : ZeroModerate := by
  intro a t A f ha hm hs h
  exact (zero_attainment ha hm hs h).2.2

theorem cap_asymptotics : CapAsymptotics := by
  obtain ⟨c,hc,hr⟩ := Local.exists_local_rows
  intro a t A f ha h
  exact ⟨CapOrder.dist_ratio hc hr ha h,CapOrder.entropy_asymptotic ha h⟩

/-- The examples attaining the profile and the entropy price need no
upper-bound theorem for general log-concave laws. -/
theorem sharp_examples (hb : initial b) :
    ∃ f : Family, UniformSymmetric f ∧ Regime f b ∧ attains b (distance f b) ∧
      attains b (leastEscape f b) ∧ Tendsto (price f) atTop (𝓝 (4/5)) := by
  obtain ⟨c,hc,hr⟩ := Local.exists_local_rows
  exact sharp_of_local hc hr hb

end Diagonal.Transition.Crossing
