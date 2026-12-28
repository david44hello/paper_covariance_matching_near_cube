-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroWeight

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)
namespace Local

/-- Both errors are measured on the same set of row indices. -/
def width (A : Frame n) (I : Finset (Fin n)) :=
  total (mat A-1) I + total (mat A.symm-1) I

theorem width_nn (A : Frame n) (I : Finset (Fin n)) : 0 ≤ width A I :=
  add_nonneg (total_nn _ _) (total_nn _ _)

def aligned (A : Frame n) (ρ : ℝ) :=
  ∀ i, rowLen (mat A - 1) i ≤ ρ ∧ rowLen (mat A.symm - 1) i ≤ ρ ∧
    rowLen (mat A.symm - 1)ᵀ i ≤ ρ

variable {A : Frame n} {ρ : ℝ}

theorem diagonal_pair (ha : aligned A ρ) (hu : ρ ≤ 1) (I : Finset (Fin n)) :
    diagSum (mat A-1) I + diagSum (mat A.symm-1) I ≤
      4 * (fac (mat A-1) I 1 + fac (mat A.symm-1) I 1) +
      2 * ρ * total (mat A-1) I := by
  let P := mat A - 1
  let Q := mat A.symm - 1
  have he : P*Q = -(P+Q) := by
    unfold P Q
    rw [Matrix.sub_mul,Matrix.mul_sub,mat_right,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [diagSum,diagSum,← Finset.sum_add_distrib,first_exact,first_exact,← Finset.sum_add_distrib,
    total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := (mul_entry P Q i).trans (mul_le_mul_of_nonneg_left (ha i).2.2 (row_nn P i))
  rw [he,Matrix.neg_apply,Matrix.add_apply,abs_neg,abs_le] at hx
  have hp := diagonal_pos P i ((ha i).1.trans hu)
  have hq := diagonal_pos Q i ((ha i).2.1.trans hu)
  have hn := individual_nn P i
  have hm := individual_nn Q i
  have hr : 0 ≤ ρ := (row_nn _ _).trans (ha i).1
  have hnn := mul_nonneg (row_nn P i) hr
  change |P i i| + |Q i i| ≤ 4 * (avg (D P i) + avg (D Q i)) + 2*ρ*rowLen P i
  apply le_trans (b := (2 * (avg (D P i) + avg (D Q i)) + rowLen P i*ρ) +
    (2 * (avg (D P i) + avg (D Q i)) + rowLen P i*ρ))
  · apply add_le_add <;> rw [abs_le] <;> constructor <;> linarith
  exact le_of_eq (by ring)

def factor := 8 + 8*crossingConst + (4*crossingConst+2) * (10+8*pairC)

theorem factor_pos : 0 < factor := by
  have := crossingConst_pos
  have := pairC_pos
  unfold factor
  positivity

/-- In the forward and reverse estimates, positive diagonal changes cost
first crossings. The sum of the two diagonal changes is second order. -/
theorem two_sides {r : ℝ} (hr : 0 < r) (hh : Wide r) (ha : aligned A ρ)
    (hp : 0 < ρ) (hu : ρ ≤ 1) (I : Finset (Fin n)) (hs : width A I ≤ 1) :
    r * width A I ≤ factor * (tv (cube n) (reference A) + width A I ^ 2 + ρ * width A I) := by
  have h₁ : total (mat A-1) I ≤ width A I := le_add_of_nonneg_right (total_nn _ _)
  have h₂ : total (mat A.symm-1) I ≤ width A I := le_add_of_nonneg_left (total_nn _ _)
  have hA := one_side hr hh _ I h₁ hs
  have hB := one_side hr hh _ I h₂ hs
  have hF := fac_le _ I h₁ hs
  have hG := fac_le _ I h₂ hs
  rw [tv_inverse] at hB hG
  let t := tv (cube n) (reference A)
  let w := width A I
  have ht : 0 ≤ t := tv_nonneg _ _
  have hw : 0 ≤ w := width_nn _ _
  have h' : 0 ≤ ρ*w := mul_nonneg hp.le hw
  have hc := crossingConst_pos
  have hj := pairC_pos
  have hD : diagSum (mat A-1) I + diagSum (mat A.symm-1) I ≤
      (10+8*pairC) * (t + w^2 + ρ*w) := by
    have h := diagonal_pair ha hu I
    refine h.trans ?_
    unfold t w
    linarith only [hF,hG,ht,h',mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_nonneg hj.le ht,mul_nonneg hj.le h',sq_nonneg w]
  have hsum : r * width A I ≤ 8*t + 8*crossingConst*w^2 +
      (4*crossingConst+2)*(diagSum (mat A-1) I + diagSum (mat A.symm-1) I) := by
    rw [show r * width A I = r * total (mat A-1) I + r * total (mat A.symm-1) I from mul_add _ _ _]
    unfold t w; linarith only [hA,hB]
  change r * width A I ≤ factor * (t + w^2 + ρ*w)
  unfold factor
  linarith only [hsum,mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*crossingConst+2 by positivity),
    ht,h',sq_nonneg w,mul_nonneg hc.le ht,mul_nonneg hc.le h']

end Local
end Diagonal.Transition.Crossing
