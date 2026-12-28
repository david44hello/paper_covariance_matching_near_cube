-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Linear
public import Diagonal.Escape
public import Diagonal.Match

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

/-! Inputs from the literature used in the deductions of §§1–12. These
are predicates on the stated estimates. A theorem that needs them takes
them as arguments. No instance or proof is postulated here. -/

namespace Published

/-- The applications of Prékopa to half-space probabilities, level sets of
a tilted density and coordinate projections of a convex restriction. -/
structure Prekopa : Prop where
  halfspace : Linear.HalfspaceMidpoint
  level : Linear.Prekopa
  coordinate : Escape.Projections

/-- The Poincaré estimate of Song and Zhang, v3, Theorem 6.1, on quadratics
with a centered law and covariance operator norm at most one. -/
abbrev QuadraticPoincare := Escape.Poincare

/-- The even local entropy estimate from LocalTV, Theorem 1.1. -/
abbrev LocalEntropy := Escape.LocalTV

theorem even_lower (h : LocalEntropy) :
    ∃ δ L, 0 < δ ∧ 0 < L ∧ Match.EvenGapLower δ L := by
  obtain ⟨c,r,hc,hr,hl⟩ := h
  refine ⟨r,c⁻¹,hr,by positivity,?_⟩
  intro n hn f hf he hd
  rw [le_inv_mul_iff₀ hc]
  exact hl hn hf (Match.even_centered he) he hd.le

end Published
end Diagonal
