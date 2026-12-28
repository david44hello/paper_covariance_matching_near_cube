-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Results
public import Diagonal.Headline
public import Diagonal.ShapePositive
public import Diagonal.ZeroRow
public import Diagonal.NormalShape
public import Diagonal.CompareCaps
public import Diagonal.PoincareApplication

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition

theorem zero_upper_rows : Shape.ZeroUpper :=
  fun hf ha D hd => zero_row_upper hf ha D hd

theorem initial_range : ProfileClaim :=
  profile_of_zero (Shape.small_crossings zero_upper_rows)

theorem equality_criterion : RigidityClaim :=
  full_criterion initial_range
    (Shape.direction zero_upper_rows Envelope.compression (fun _ hb => Envelope.block_clt hb.le)
      (fun _ hb hm => Shape.near_size hb hm)) compare_caps

theorem sharp_cost : PriceClaim := full_cost equality_criterion

end Diagonal.Transition

namespace Diagonal.Paper
open Asymptotics

/-- Theorem A. -/
theorem headline :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ → ℝ, Transition.small a →
      ∃ K : ∀ n, Set (V n), (∀ n, SymmetricBody (K n)) ∧
        Transition.ratio (fun n => d (uniform (K n))) a ∧
        (∀ᶠ n in atTop, c * Transition.matchedOrder n (a n) ≤ dc (uniform (K n))) ∧
        (Tendsto (fun n => scale n (a n)) atTop atTop →
          Tendsto (fun n => dc (uniform (K n))) atTop (𝓝 1)) :=
  introductory

/-- Theorem 1.1. -/
theorem strips {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    (∃ p c, 0 < p ∧ p < 1 ∧ 0 < c ∧ SmallVolumeStrips p c) ∧ StripSharpness :=
  (local_estimates hc hg hp.1 (PoincareApplication.paths hp)).strips.2

/-- Theorem 1.2. -/
theorem peak {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    ∃ p c M, 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p c M :=
  (local_estimates hc hg hp.1 (PoincareApplication.paths hp)).strips.1

/-- Theorem 1.3. -/
theorem hellinger {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (f : Density n), IsLaw f → OnCube f →
      Pair f ρ → J f ≤ K * Z f :=
  LocalResults.hellinger (local_estimates hc hg hp.1 (PoincareApplication.paths hp)).stability

/-- Theorem 1.4. -/
theorem linear {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    Escape.LinearTheorem :=
  LocalResults.linear (local_estimates hc hg hp.1 (PoincareApplication.paths hp)).stability

/-- Theorem 1.5. -/
theorem escape_estimate {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) (hl : Escape.LocalTV) :
    Escape.Conclusion :=
  (local_estimates hc hg hp.1 (PoincareApplication.paths hp)).escape_bound (PoincareApplication.escape hp) hl

/-- Theorem 11.1. -/
theorem matching :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    (∀ u : ∀ k, Density k, (∀ᶠ k in atTop, IsLaw (u k) ∧ Centered (u k)) →
      ((fun k => d (u k)) =o[atTop] (fun k : ℕ => 1 / (Real.sqrt k * Real.log k))) →
      Tendsto (fun k => ec (u k)) atTop (𝓝 0)) :=
  Match.Shells.matching

/-- Theorem 12.1. -/
theorem gap {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) (hl : Escape.LocalTV) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) :=
  (local_estimates hc hg hp.1 (PoincareApplication.paths hp)).signed_comparison (PoincareApplication.escape hp) hl

/-- Theorem 13.1. -/
theorem rotation :
    Transition.RotationClaim :=
  Transition.CapOrder.rotation_unconditional

/-- Proposition 14.1. -/
theorem overlap :
    Transition.OverlapClaim ∧
    (∀ {n : ℕ} {K : Set (V n)}, Body K → Isotropic (uniform K) →
      1 - dc (uniform K) = min 1 (Real.exp (G (uniform K) / 2)) * Transition.bestSurvival (uniform K)) :=
  ⟨Transition.Crossing.proposition_14_1, fun h h' => Transition.matched_overlap h h'⟩

/-- Theorem 15.1. -/
theorem profile :
    Transition.ProfileClaim ∧ (∀ b : ℝ, 0 ≤ b → b ≤ 1 → Transition.initial b) :=
  ⟨Transition.initial_range,fun _ h h' => InitialUnit.initial_of_le_one h h'⟩

/-- Proposition 15.2. -/
theorem rigidity :
    Transition.RigidityClaim :=
  Transition.equality_criterion

/-- Corollary 15.3. -/
theorem price :
    Transition.PriceClaim :=
  Transition.sharp_cost

/-- Theorem 16.1. -/
theorem envelope :
    Envelope.EnvelopeClaim :=
  theorem_16_1

end Diagonal.Paper
