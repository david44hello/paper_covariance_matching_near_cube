-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Frames

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open LogConcaveEntropy278.Affine (mat transform)

theorem matched_iff {n : ℕ} {f : Density n} (hf : Isotropic f) (A : Frame n) :
    Matched f A ↔ Orthogonal A := by
  unfold Matched Orthogonal
  rw [← reference_cov, ← show (3 : ℝ) • cov f = 1 from hf]
  exact (smul_right_injective (Matrix (Fin n) (Fin n) ℝ)
    (by norm_num : (3 : ℝ) ≠ 0)).eq_iff.symm


end Transition
end Diagonal
