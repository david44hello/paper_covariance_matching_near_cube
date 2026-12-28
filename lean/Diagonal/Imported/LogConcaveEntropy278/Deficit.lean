-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Imported.LogConcaveEntropy278.Coordinates
public import Diagonal.Imported.LogConcaveEntropy278.Affine
public import Diagonal.Imported.LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {m k : ℕ} {p : Vec m × Vec k → ℝ} {f s : Vec m → ℝ} {g : Vec k → ℝ}

def cubeGap (f : Vec m → ℝ) : ℝ := gap (entropy volume f) (cov f)

theorem cubeGap_affine (A : Vec m ≃ₗ[ℝ] Vec m) (b : Vec m)
    (hf : Law volume f) (h2 : FiniteSecondMoments f) :
    cubeGap (transform A b f) = cubeGap f := gap_invariant A b hf h2

end LogConcaveEntropy278
