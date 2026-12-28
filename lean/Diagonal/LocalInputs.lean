-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompactFits
public import Diagonal.EscapeFinal
public import Diagonal.StripsFinal

@[expose] public section
noncomputable section
namespace Diagonal.LocalResults
open Affinity
variable {C P : ℝ}

/-- The path and variance theorems are taken with their dimension-free
constants. All coordinate error estimates use B = 4. -/
theorem from_flat (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hP : 0 < P) (hp : Paths.Lifting.Poincare P)
    (hf : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → FlatProjections 4 ρ) :
    AnalyticInputs 4 C := by
  have hhalf := hf (1/2) (by norm_num) (by norm_num)
  have hu := Paths.path_inputs hc hg
  exact ⟨le_rfl,hu,CompactFits.with_test le_rfl hu hp hhalf,
    fun ρ h h' => CompactFits.Profile.moments le_rfl hu hp (hf ρ h h'),
    hf, CompactFits.box_flatness le_rfl hhalf,CompactFits.fixed_fits le_rfl hc hg hP hp hhalf⟩

end Diagonal.LocalResults
