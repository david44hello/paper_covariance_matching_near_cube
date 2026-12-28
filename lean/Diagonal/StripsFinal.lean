-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Parallel
public import Diagonal.Stability
@[expose] public section
noncomputable section
namespace Diagonal.LocalResults

theorem AnalyticInputs.strips {B C : ℝ} (h : AnalyticInputs B C) :
    (∃ p c M, 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p c M) ∧
    (∃ p c, 0 < p ∧ p < 1 ∧ 0 < c ∧ SmallVolumeStrips p c) ∧ StripSharpness := by
  obtain ⟨_,_,ha⟩ := Parallel.angleUpper
  exact LocalResults.strips h.stability ha

end Diagonal.LocalResults
