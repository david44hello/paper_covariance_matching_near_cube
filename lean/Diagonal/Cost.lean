-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.LimitResults
public import Diagonal.PricePairs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition

theorem pair_estimate : PairBound 400 :=
  ⟨1/200,by norm_num,fun _ hf ht hs u => Pairs.all_pairs hf ht hs u⟩

/-- All the estimates in the proof of the lower bound for the cost,
once the omitted mass has been localized on a signed diagonal. -/
theorem localized_cost {b : ℝ} {f : Family} (hf : Regime f b)
    {A : Basis} (ha : Near f A) {u : ∀ n, V n} (hu : ∀ᶠ n in atTop, Signed (u n))
    (hc : concentrated (reframe f A) u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 4/5 - ε ≤ price f n :=
  cost_lower hf ha (cost_of_pairs Match.Shells.slices pair_estimate hf ha hu hc)

theorem sharp_price {C : ℝ} (hC : 0 < C) (hr : CapOrder.LocalRows C)
    (hu : RigidityClaim) (hz : SmallCrossings) (hzero : ZeroRows) (hl : AxisLimit) :
    PriceClaim :=
  price_of_inputs hC hr hu hz hzero hl pair_estimate

end Diagonal.Transition
