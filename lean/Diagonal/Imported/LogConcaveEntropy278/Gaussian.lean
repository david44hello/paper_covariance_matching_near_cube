-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Diagonal.Imported.LogConcaveEntropy278.Density
public import Diagonal.Imported.LogConcaveEntropy278.Port.Papers.arxiv_2605_04246.Measures
public import Diagonal.Imported.LogConcaveEntropy278.Port.TauCeti.Probability.Moments.Covariance.Basic

@[expose] public section
noncomputable section

open _root_.MeasureTheory ProbabilityTheory InformationTheory
open Papers.arxiv_2605_04246
open scoped ENNReal

namespace LogConcaveEntropy278

variable {ι : Type*} [Fintype ι]

/-- The covariance of an absolutely continuous probability law with a finite second
moment is nonsingular. The following entropy estimate therefore uses a real logarithm. -/
theorem Law.covMatrix_posDef {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f)) :
    (TauCeti.covMatrix (densityMeasure volume f)).PosDef := by
  let _ := hf.prob
  exact posDef_covMatrix_of_absolutelyContinuous_volume h2 (densityMeasure_ac _ _)

variable [DecidableEq ι]

end LogConcaveEntropy278
