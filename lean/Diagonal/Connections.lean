-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.LocalResults
public import Diagonal.CompactTests
public import Diagonal.QuadraticMGF

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace LocalResults

/-- Inputs to the compact-test argument from the estimates on sections. -/
structure Sections (B : ℝ) : Prop where
  large : 4 ≤ B
  flat : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Affinity.FlatProjections B ρ
  moments : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Affinity.ProfileEstimate B ρ
  paths : CompactTests.Paths B (1/2)
  testPaths : CompactTests.TestPaths B (1/2) CompactTests.fixed
  fits : Affinity.Fits B CompactTests.fixed

variable {B : ℝ}

theorem Sections.stability (h : Sections B) : StabilityInputs B := by
  have hex := OneDim.marginalExpansion h.large
  have hs := CompactTests.affinity_tests CompactTests.fixed_test OneDim.scalar
    one_pos h.large hex h.paths h.testPaths h.fits
  obtain ⟨K,g,hK,_,ht⟩ := CompactTests.fixed_linear OneDim.scalar one_pos
    h.large hex h.paths h.testPaths
  exact ⟨h.large,h.flat,h.moments,hs,K,g,hK,ht⟩

/-- One-dimensional estimates and a single compact test suffice for the
variance, affinity, regression and linear-correction steps. -/
theorem Sections.comparison (h : Sections B) {C : ℝ} (ha : PeakProof.AngleUpper C) :
    (∃ p c M, 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p c M) ∧
    (∃ p c, 0 < p ∧ p < 1 ∧ 0 < c ∧ SmallVolumeStrips p c) ∧ StripSharpness :=
  strips h.stability ha

/-- Once the constant in the exterior shell estimates is large enough,
the same local test controls the signed estimate in §12, while the
independent quadratic estimate in §11 holds already with constant 96. -/
theorem Sections.controls (h : Sections B) :
    ∃ C₀ : ℝ, 96 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Match.CubeMoment C ∧ Match.TestBound C := by
  obtain ⟨D,_,ht⟩ := CompactTests.fixed_match OneDim.scalar one_pos h.large
    (OneDim.marginalExpansion h.large) h.paths h.testPaths
  exact ⟨max 96 D,le_max_left _ _,fun C hc =>
    ⟨Match.cubeMoment_of_le ((le_max_left _ _).trans hc),ht C ((le_max_right _ _).trans hc)⟩⟩

end LocalResults
end Diagonal
