-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Shells
public import Diagonal.Stability

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.LocalResults
open Match.Shells
variable {B C : ℝ}

/-- The threshold in the shell estimates is chosen after fixing the
compact test constants. In this way the same C works for both estimates. -/
theorem AnalyticInputs.gap (h : AnalyticInputs B C) (pr : Escape.Projections)
    (hp : Published.QuadraticPoincare) (hm : Escape.MarginalInput)
    (hl : Published.LocalEntropy) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) := by
  obtain ⟨D,hD,hcontrols⟩ := h.controls
  have hlarge : coeff ≤ max coeff D := le_max_left _ _
  have hmin : D ≤ max coeff D := le_max_right _ _
  exact LocalResults.gap (p := parameters _ hlarge)
    ((show (2:ℝ) ≤ 96 by norm_num).trans (hD.trans hmin)) (slices_of_le hlarge)
    (hcontrols _ hmin).2 h.stability pr hp hm hl

end Diagonal.LocalResults
