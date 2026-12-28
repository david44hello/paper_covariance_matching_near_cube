-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Imported.LogConcaveEntropy278.Peak
public import Diagonal.Imported.LogConcaveEntropy278.Tail
public import Diagonal.Imported.LogConcaveEntropy278.Finiteness
public import Diagonal.Imported.LogConcaveEntropy278.Affine
public import Diagonal.Imported.LogConcaveEntropy278.Basic
public import Diagonal.Imported.LogConcaveEntropy278.Deficit
public import Diagonal.Imported.LogConcaveEntropy278.LiftTV
public import Diagonal.Imported.LogConcaveEntropy278.Port.TauCeti.Analysis.Convex.Measure

@[expose] public section
noncomputable section

open MeasureTheory Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278

/-- A representative of a log-concave density. No centering or symmetry conditions. -/
structure LogLaw {n : ℕ} (f : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  upper : UpperSemicontinuous f
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

namespace LogLaw

variable {n : ℕ} {f : Vec n → ℝ}

theorem mode (hf : LogLaw f) : ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z :=
  exists_mode hf.nonneg hf.mass hf.upper hf.concave

theorem moments (hf : LogLaw f) : FiniteSecondMoments f := by
  obtain ⟨z,hz,hbound⟩ := hf.mode
  refine finiteSecondMoments_of_mode hf.nonneg hf.mass hf.upper hf.concave hz hbound ?_
  exact compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (by positivity)

theorem law (hf : LogLaw f) : Law volume f := by
  obtain ⟨_,_,hb⟩ := hf.mode
  exact law_of_bounded_finiteSecondMoments hf.nonneg hf.mass hb hf.moments

theorem positive_covariance (hf : LogLaw f) : (cov f).PosDef := cov_posDef hf.law hf.moments

theorem affine (hf : LogLaw f) (A : Vec n ≃ₗ[ℝ] Vec n) (b : Vec n) :
    entropy volume (transform A b f) = entropy volume f + Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| ∧
      cov (transform A b f) = mat A * cov f * (mat A).transpose ∧
      cubeGap (transform A b f) = cubeGap f :=
  ⟨entropy_transform A b hf.law, cov_transform A b hf.law hf.moments,
    cubeGap_affine A b hf.law hf.moments⟩

end LogLaw
end LogConcaveEntropy278
