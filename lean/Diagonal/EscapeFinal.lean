-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Marginals
public import Diagonal.ShellResults
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.LocalResults
variable {B C : ℝ}

theorem AnalyticInputs.escape_bound (h : AnalyticInputs B C)
    (hp : Published.QuadraticPoincare) (hl : Published.LocalEntropy) : Escape.Conclusion :=
  Marginals.conclusion (linear h.stability) hp hl

theorem AnalyticInputs.signed_comparison (h : AnalyticInputs B C)
    (hp : Published.QuadraticPoincare) (hl : Published.LocalEntropy) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) :=
  h.gap Marginals.projections hp Marginals.marginalInput hl

end Diagonal.LocalResults
