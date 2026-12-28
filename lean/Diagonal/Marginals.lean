-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Escape
public import Diagonal.MarginalsProjection
public import Diagonal.MarginalsPlane
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals

open Escape
variable {n : ℕ} {f : Density n}

/-- The marginals and the disintegration can be chosen without any
centering, variance or pair condition. -/
theorem profiles (hf : IsLaw f) {B : ℝ} (hb : 1000 ≤ B) :
    MarginalProfiles f B := by
  cases n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ => ⟨lines hf,fun i => Fin.elim0 i⟩⟩
  | succ n =>
    refine ⟨Affinity.marginal f,fun i => ⟨coord hf i,coord_upper hf i,
      Affinity.marginal_nonneg hf i,coord_lc hf i⟩,?_,fun hop => ⟨lines hf,raw hf hop hb⟩⟩
    intro i j hij
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    cases n with
    | zero => exact Fin.elim0 k
    | succ n => exact ⟨_,plane hf i k⟩

theorem marginalInput : Escape.MarginalInput := by
  intro ρ _ _
  exact ⟨1000,fun _ hb _ _ hf _ _ _ => profiles hf hb⟩

/-- The remaining inputs to Theorem 1.5 after discharging both marginal hypotheses. -/
theorem conclusion (linear : Escape.LinearTheorem) (quad : Escape.Poincare)
    (localTV : Escape.LocalTV) : Escape.Conclusion :=
  Diagonal.theorem_1_5 linear projections quad marginalInput localTV


end Diagonal.Marginals
