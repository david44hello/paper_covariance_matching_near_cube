-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftInterior
public import Diagonal.PathsLiftFlat
public import Diagonal.PathsLiftDifferentiation
public import Diagonal.PathsAssembly

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths

/-- The approximation and differentiation inputs of §3 are discharged.
Only the two geometric conclusions of Lemma 4.1 in DOI 10.5281/zenodo.25675795 are needed. -/
theorem path_inputs {C : ℝ} (hC : 1 ≤ C) (h : Projection41 C) : PathInputs C :=
  ⟨hC,h,approximation,differentiation⟩

open Affinity Transport

theorem conditional_transport {C R a b : ℝ} {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
    (hp : Projection41 C) (hC : 0 ≤ C)
    (hf : IsLaw f) (ho : OnCube f) (hR : 1 ≤ R) (S : Sections f i R)
    (ha : a ∈ S.I) (hb : b ∈ S.I) (hab : a ≤ b) :
    ∃ P : Joint (Fin n), PathEstimate (S.A a) (S.A b) (S.A ((a+b)/2)) P
      (gap (potential f i) a b) (C*R*pathLength a b S.g ^ 2) :=
  section_path hC hp approximation differentiation hf ho hR S ha hb hab

end Diagonal.Paths
