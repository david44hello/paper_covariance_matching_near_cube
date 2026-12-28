-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.LevelProjection
public import Diagonal.SlopeExist
public import Diagonal.SectionConclusion
public import Diagonal.Assembly
public import Diagonal.MatchTest
public import Diagonal.EscapeFrames

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

/-! The hypotheses below describe intermediate estimates on cube laws.
The scalar lemma, marginal expansion, affine level projections and the
entire two-coordinate strip comparison are supplied by the library. -/
namespace LocalResults

open Affinity

structure StabilityInputs (B : ℝ) : Prop where
  large : 4 ≤ B
  flat : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → FlatProjections B ρ
  moments : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ProfileEstimate B ρ
  tests : ∃ (h : ℝ → ℝ) (H : ℝ), BoundedTest h H ∧
    Eval (fun t => h t * line t) 0 ∧ Eval (fun t => h t * t * line t) (1/3) ∧
    RectangleInputs B h ∧ Fits B h
  direction : ∃ (K : ℝ) (g : ℝ → ℝ), 1 ≤ K ∧ Linear.Tests K g

variable {B : ℝ}

theorem earlier (h : StabilityInputs B) : Earlier B 1 :=
  ⟨h.large,one_pos,le_rfl,OneDim.scalar,OneDim.marginalExpansion h.large,h.flat,h.moments,h.tests⟩

theorem hellinger (h : StabilityInputs B) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (f : Density m), IsLaw f → OnCube f →
      Pair f ρ → J f ≤ C * Z f :=
  hellinger_of_affinity (earlier h) ρ hρ hρ'

theorem linear (h : StabilityInputs B) : Escape.LinearTheorem := by
  obtain ⟨K,g,hK,ht⟩ := h.direction
  exact theorem_1_4 (Assembly.hellinger (earlier h))
    ⟨K,g,hK,Assembly.scalar (earlier h) (by simpa using hK),ht⟩
    Linear.halfspace_midpoint Linear.minimizer_existence Linear.tail_log_concave

/-- Theorems 1.1 and 1.2, conditional on the analytic stability estimates
and the small-angle bound of Lemma 2.3. -/
theorem strips {C : ℝ} (h : StabilityInputs B) (ha : PeakProof.AngleUpper C) :
    (∃ p c M, 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p c M) ∧
    (∃ p c, 0 < p ∧ p < 1 ∧ 0 < c ∧ SmallVolumeStrips p c) ∧ StripSharpness := by
  obtain ⟨H,_,hh⟩ := hellinger h (9/10) (by norm_num) (by norm_num)
  obtain ⟨L,_,hl⟩ := linear h (9/10) (by norm_num) (by norm_num)
  have hd := PeakProof.from_stability (H := H) (L := L)
    (fun {_} {f} _ hf ho hp => hh f hf ho hp)
    (fun {n} {f} hn hf ho hp => by
      let : NeZero n := ⟨by omega⟩
      exact (hl f hf ho hp).1) ha
  exact ⟨hd, density_to_body hd⟩

theorem escape_bound (h : StabilityInputs B) (pr : Escape.Projections)
    (hp : Published.QuadraticPoincare) (hm : Escape.MarginalInput)
    (hl : Published.LocalEntropy) : Escape.Conclusion :=
  theorem_1_5 (linear h) pr hp hm hl

/-- Theorem 12.1, with the escape inputs and the moment-test estimates
shared instead of taking a matched-distance or a covariance estimate as input. -/
theorem gap {p : Match.Params} (hC : 2 ≤ p.C) (hs : p.Slices)
    (test : Match.TestBound p.C) (h : StabilityInputs B) (pr : Escape.Projections)
    (hp : Published.QuadraticPoincare) (hm : Escape.MarginalInput)
    (hl : Published.LocalEntropy) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) :=
  theorem_12_1 hC hs (Match.section_mean_from_test hC (Escape.scalar_input (linear h) pr) test)
    (linear h) pr hp hm hl

end LocalResults
end Diagonal
