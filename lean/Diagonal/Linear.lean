-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearContact
public import Diagonal.LinearProjection
public import Diagonal.LinearFit
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open Linear

/-- Theorem 1.4 of version 1.80, with the remaining analytic inputs displayed.
All constants precede the dimension and the density. The square-root affinity
theorem is used both at ρ and at the absolute threshold 1/2. -/
theorem theorem_1_4
    (thirteen : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ H : ℝ, 0 < H ∧ Hellinger ρ H)
    (scalar_and_tests : ∃ (K : ℝ) (h : ℝ → ℝ), 1 ≤ K ∧ Scalar K ∧ Tests K h)
    (halfspaces : HalfspaceMidpoint)
    (minimization : MinimizerExistence) (prekopa : Prekopa)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] (f : Density n), IsLaw f → OnCube f →
      Pair f ρ → linearError f ≤ C * Z f ∧
        tv f (cube n) ≤ C * (Z f + meanNorm f) := by
  obtain ⟨K, h, hK, scalar, tests⟩ := scalar_and_tests
  obtain ⟨R, hR, h13⟩ := thirteen ρ hρ hρ'
  obtain ⟨H, hH, hhalf⟩ := thirteen (1/2) (by norm_num) (by norm_num)
  exact uniform_bound product_pos product_estimate tests scalar hK prekopa hhalf hH h13
    (selection h13 hR (projection_bound halfspaces) (by norm_num) (by norm_num)
      (variational_of_min (minimization_of_path (minimizers_to_path minimization))))

end Diagonal
