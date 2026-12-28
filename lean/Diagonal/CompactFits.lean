-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsProfile
public import Diagonal.PathsLiftData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport


variable {B C P : ℝ}

/-- Lemma 5.2, both regression estimates for the prescribed compact test. -/
theorem fixed_fits (hb : 4 ≤ B) (hc : 1 ≤ C) (hg : Projection41 C)
    (hP : 0 < P) (hp : Poincare P) (hf : FlatProjections B (1/2)) :
    Fits B CompactTests.fixed :=
  fits_of_flat hb (Paths.path_inputs hc hg) hP hp hf

/-- Lemma 5.2 in the uniform form used by the §6 induction. -/
theorem lemma_5_2 (hb : 4 ≤ B) (hc : 1 ≤ C) (hg : Projection41 C)
    (hP : 0 < P) (hp : Poincare P) (hf : FlatProjections B (1/2))
    : Diffuse B :=
  diffuse_of_flat hb (Paths.path_inputs hc hg) hP hp hf (box_flatness hb hf)

/-- Complete the earlier record using the same geometric and variance
constants and the §2 projection bounds at the required cutoffs. -/
theorem earlier (hb : 4 ≤ B) (hc : 1 ≤ C) (hg : Projection41 C)
    (hP : 0 < P) (hp : Poincare P)
    (hf : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → FlatProjections B ρ) :
    Earlier B 1 := by
  have hc' := Paths.path_inputs hc hg
  have hh := hf (1/2) (by norm_num) (by norm_num)
  have ht := with_test hb hc' hp hh
  have hq := CompactTests.FromPaths.flat_pairs (box_flatness hb hh)
  exact ⟨hb,one_pos,le_rfl,OneDim.scalar,OneDim.marginalExpansion hb,hf,
    fun ρ hr hr' => Profile.moments hb hc' hp (hf ρ hr hr'),
    CompactTests.FromPaths.fixed_tests hb hc' ht hq (fixed_fits hb hc hg hP hp hh)⟩

end Diagonal.CompactFits
