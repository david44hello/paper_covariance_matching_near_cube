-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Inputs.Published
public import Diagonal.Strips
public import Diagonal.Affinity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Assembly

variable {B κ : ℝ}

theorem variance (h : Affinity.Earlier B κ) : PeakProof.ScalarVariance := by
  intro n f hf ho i
  exact sub_nonneg.mp ((mul_nonneg h.positive.le (sq_nonneg _)).trans (h.scalar f hf ho i))

theorem scalar (h : Affinity.Earlier B κ) {K : ℝ} (hK : 1/κ ≤ K) : Linear.Scalar K := by
  intro n f hf ho
  have hz := PeakProof.trace_nonnegative (variance h hf ho)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hz)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h.positive, mul_comm]
  exact Affinity.scalar_sum h.scalar hf ho

theorem hellinger (h : Affinity.Earlier B κ) :
    ∀ ρ, 0 < ρ → ρ < 1 → ∃ H, 0 < H ∧ Linear.Hellinger ρ H := by
  intro ρ hρ hρ'
  obtain ⟨C,hC,hb⟩ := hellinger_of_affinity h ρ hρ hρ'
  exact ⟨C,hC,fun {_} _ {f} hf ho hp => hb f hf ho hp⟩

/-- Deduction of the linear correction, using the same scalar estimate as
the square-root affinity proof. -/
theorem linear (h : Affinity.Earlier B κ) (pr : Published.Prekopa)
    (tests : ∃ (K : ℝ) (g : ℝ → ℝ), 1 ≤ K ∧ 1/κ ≤ K ∧ Linear.Tests K g)
    (variation : Linear.MinimizerExistence) : Escape.LinearTheorem := by
  obtain ⟨K,g,hK,hκ,ht⟩ := tests
  exact theorem_1_4 (hellinger h) ⟨K,g,hK,scalar h hκ,ht⟩ pr.halfspace variation pr.level

/-- Density bounds and the convex body theorem use the same small-angle
and section estimates. Both sharpness counterexamples are unconditional. -/
theorem strips {C K δ : ℝ} (h : Affinity.Earlier B κ) (lin : Escape.LinearTheorem)
    (angle : PeakProof.AngleUpper C) (hK : 24 ≤ K) (hδ : 0 < δ)
    (hsec : PeakProof.OrderedSections κ K (2 * (8 * (1 + C^2))) δ) :
    (∃ p c M, 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p c M) ∧
    (∃ p c, 0 < p ∧ p < 1 ∧ 0 < c ∧ SmallVolumeStrips p c) ∧ StripSharpness := by
  obtain ⟨H,_,hh⟩ := hellinger_of_affinity h (9/10) (by norm_num) (by norm_num)
  obtain ⟨L,_,hl⟩ := lin (9/10) (by norm_num) (by norm_num)
  have hd := theorem_1_2 (H := H) (L := L)
    (fun {_} {f} _ hf ho hp => hh f hf ho hp)
    (fun {n} {f} hn hf ho hp => by
      let : NeZero n := ⟨by omega⟩
      exact (hl f hf ho hp).1)
    (variance h) angle h.positive hK hδ hsec
  exact ⟨hd, density_to_body hd⟩

/-- Use Theorem 1.5 to supply both small-escape estimates of §12. -/
theorem escape_input (lin : Escape.LinearTheorem) (pr : Published.Prekopa)
    (poincare : Published.QuadraticPoincare) (profiles : Escape.MarginalInput)
    (localEntropy : Published.LocalEntropy) : Match.EscapeBounds := by
  obtain ⟨_,_,h⟩ := theorem_1_5 lin pr.coordinate poincare profiles localEntropy
  intro ρ hρ hρ'
  obtain ⟨C,δ,hC,hδ,hb⟩ := h ρ hρ hρ'
  refine ⟨δ,C,hδ,hC,?_⟩
  intro n hn f hf hc hv hp he
  have h' := hb hn hf hc hv hp
  exact ⟨h'.2.1, (h'.2.2 he.le).2.2.1⟩

end Assembly
end Diagonal
