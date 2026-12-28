-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitExp
public import Diagonal.FlatLimitStone

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

theorem cube_limit {n : ℕ} {P : LawOn n} {B ρ : ℝ} {D : ℕ → Block n}
    (h : Regime B ρ D) (hw : Weak D P) : μ P = μ (refLaw n).prob :=
  identify hw.supp (refLaw n).support (exp_eq h hw)
end Diagonal.FlatLimit
