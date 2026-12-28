-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Connections
public import Diagonal.CompactFits

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.LocalResults
open Affinity CompactTests.FromPaths

variable {B C : ℝ}

structure AnalyticInputs (B C : ℝ) : Prop where
  large : 4 ≤ B
  paths : Paths.PathInputs C
  data : WithTest B (1/2) CompactTests.fixed
  moments : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ProfileEstimate B ρ
  flat : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → FlatProjections B ρ
  pair : BoxFlatness B (1/2)
  fits : Fits B CompactTests.fixed

namespace AnalyticInputs
variable (h : AnalyticInputs B C)
include h

theorem stability : StabilityInputs B := by
  have hu := h.data
  have hpair := flat_pairs h.pair
  obtain ⟨K,g,hK,_,ht⟩ := fixed_linear h.large h.paths hu hpair
  exact ⟨h.large,h.flat,h.moments,
    fixed_tests h.large h.paths hu hpair h.fits,K,g,hK,ht⟩

theorem controls :
    ∃ C₀ : ℝ, 96 ≤ C₀ ∧ ∀ c : ℝ, C₀ ≤ c →
      Match.CubeMoment c ∧ Match.TestBound c := by
  obtain ⟨D,_,ht⟩ := fixed_match h.large h.paths
    h.data (flat_pairs h.pair)
  exact ⟨max 96 D,le_max_left _ _,fun c hc =>
    ⟨Match.cubeMoment_of_le ((le_max_left _ _).trans hc),ht c ((le_max_right _ _).trans hc)⟩⟩

end AnalyticInputs
end Diagonal.LocalResults
