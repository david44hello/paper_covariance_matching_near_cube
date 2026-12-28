-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Shells
public import Diagonal.PriceEntropy
public import Diagonal.PriceMoments
public import Diagonal.CapOrder
public import Diagonal.Crossing
public import Diagonal.Mixture
public import Diagonal.OmittedMoments

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open CapOrder
variable {C : ℝ}

theorem cap_asymptotics (hC : 0 < C) (hr : LocalRows C) :
    CapAsymptotics := by
  intro a t A f ha hf
  have h := CapOrder.sharpness hC hr a t A f ha hf
  exact ⟨h.1,h.2.1⟩

/-- The positive profile uses the Gaussian envelope. The proof of the
envelope does not use the profile. The zero profile uses a relative
estimate for the crossings. -/
theorem initial_profile (hC : 0 < C) (hr : LocalRows C)
    (hz : SmallCrossings) (hzero : ZeroRows) (hl : AxisLimit)
    (hcut : ∀ b, 0 < b → Envelope.ProfileCutoff b) (hcomp : Envelope.Compression)
    (hmodels : ∀ b, 0 < b → Envelope.ModelInputs b) : ProfileClaim :=
  profile (envelope hcut hcomp hmodels)
    (fun _ hb _ => GaussianRows.rowComparison_of_nonneg hb.le) hz
    (cap_asymptotics hC hr) hzero hl

/-- Propositions 14.1 and 15.2 use the same estimated cap tail and the
same control of rows far from coordinate axes. -/
theorem rigidity_of_inputs (hu : ProfileClaim)
    (hd : SpectralDirection) (hcompare : CompareCaps) (hz : ZeroModerate) :
    RigidityClaim :=
  rigidity hu (moments_of_slices Match.Shells.slices) signed_tail strict_tail hd hcompare hz Crossing.proposition_14_1

def PairBound (C : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (g : Density n), IsLaw g → 0 < tv g (cube n) →
    tv g (cube n) < δ → ∀ u : V n, -(C * n) ≤ pairScore g u

theorem cost_of_pairs {p : Match.Params} (hs : p.Slices) {K : ℝ} (hp : PairBound K)
    {b : ℝ} {f : Family} (hf : Regime f b) {A : Basis} (ha : Near f A)
    {u : ∀ n, V n} (hu : ∀ᶠ n in atTop, Signed (u n)) (hc : concentrated (reframe f A) u) :
    CostInputs (reframe f A) u (max (Match.exteriorC p.C p.c) K) := by
  obtain ⟨δ,hδ,hpair⟩ := hp
  obtain ⟨hsmall,hg⟩ := near_law hf ha
  obtain ⟨hm,hx⟩ := Tilt.near_moments hf ha hu hc
  refine ⟨?_,?_,hm,hx⟩
  · filter_upwards [eventual_entropy_price hs hf ha,hg] with n hn hl
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.2.le) _).trans hn
  filter_upwards [hg,hsmall.2.eventually_lt_const hδ] with n hn hd
  exact (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))).trans
    (hpair _ hn.1 hn.2 hd _)

theorem price_of_inputs (hC : 0 < C) (hr : LocalRows C)
    (hu : RigidityClaim) (hz : SmallCrossings) (hzero : ZeroRows) (hl : AxisLimit)
    {K : ℝ} (hp : PairBound K) : PriceClaim :=
  price_corollary hu (cap_asymptotics hC hr) Crossing.proposition_14_1 hz hzero hl
    (fun _ hf _ ha _ hsign hcon => ⟨_, cost_of_pairs Match.Shells.slices hp hf ha hsign hcon⟩)

end Transition
end Diagonal
