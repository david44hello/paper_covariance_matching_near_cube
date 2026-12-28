-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.RotateBlocks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Correction
open Envelope
variable {n k : ℕ} {B : Blocks n k}

def diagCost (X : Sq n) := ∑ i, |X i i|
def rows (X : Sq n) := ∑ i, rowLen X i

theorem row_sq (X : Sq n) (i : Fin n) : rowLen X i ^ 2 = ∑ j, X i j ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem row_le (X : Sq n) (i : Fin n) : rowLen X i ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [row_sq,frob_sq]
  exact Finset.single_le_sum (f := fun i => ∑ j, X i j ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem row_cost (X : Sq n) : rows X ≤ Real.sqrt n * ‖X‖ := by
  rw [← mv_frob]
  exact Match.row_cost _

theorem rows_add (X Y : Sq n) : rows (X+Y) ≤ rows X + rows Y := by
  unfold rows
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change Match.row (X+Y) i ≤ Match.row X i + Match.row Y i
  rw [Match.row_norm,Match.row_norm,Match.row_norm]
  exact norm_add_le (WithLp.toLp 2 (fun j => X i j) : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 (fun j => Y i j) : EuclideanSpace ℝ (Fin n))

theorem rows_smul (t : ℝ) (X : Sq n) : rows (t • X) = |t| * rows X := by
  unfold rows
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rowLen,Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem diag_cost (X : Sq n) : diagCost X ≤ rows X :=
  Finset.sum_le_sum (fun i _ => Match.entry_row X i i)

theorem diag_cost_add (X Y : Sq n) : diagCost (X+Y) ≤ diagCost X + diagCost Y := by
  unfold diagCost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem diag_smul (t : ℝ) (X : Sq n) : diagCost (t • X) = |t| * diagCost X := by
  simp only [diagCost,Matrix.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

theorem removed_diagonal (X : Sq n) :
    rows (erase X Finset.univ - X) = diagCost X := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowLen,Finset.sum_eq_single i]
  · simp [erase,Real.sqrt_sq_eq_abs]
  · intro j _ hj
    simp [erase,Ne.symm hj]
  · simp

theorem rows_sparse (X : Sq n) (S : Finset (Fin n)) (hs : ∀ i ∉ S, ∀ j, X i j = 0) :
    rows X ≤ Real.sqrt S.card * ‖X‖ := by
  have h : rows X = ∑ i ∈ S, rowLen X i :=
    (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by simp [rowLen,hs i hi])).symm
  rw [h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),frob_sq]
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := rowLen X)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [row_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

theorem retain_norm (B : Blocks n k) (D : Sq n) : ‖B.retain D‖ ≤ ‖D‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq,frob_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Blocks.retain,Matrix.of_apply]
  split <;> simp [sq_nonneg]

theorem discrepancy (B : Blocks n k) {D : Sq n} (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (C : Sq k) (W : Skew k) :
    rows (target B D W - B.lift (C + W.val)) ≤
    Real.sqrt n * ‖B.retain D - B.lift C‖ + 3 * Real.sqrt (omitted B).card := by
  let E := D + mixed B D - B.retain D
  have hn : ‖E‖ ≤ 3 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (retain_norm B D)).trans
      (by linarith only [mixed_norm B D, (frob_le_trace hd).trans ht]))
  have he : rows E ≤ 3 * Real.sqrt (omitted B).card := by
    rw [mul_comm]
    refine (rows_sparse E (omitted B) ?_).trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
    intro i hi j
    have hh : retained B i := by simpa [omitted] using hi
    have hh' := target_row B hh D W j
    simp only [target,Matrix.add_apply] at hh'
    simp only [E,Matrix.sub_apply,Matrix.add_apply]
    linarith only [hh']
  have hL : B.lift (C + W.val) = B.lift C + B.lift W.val := by
    simp only [Blocks.lift,Matrix.mul_add,Matrix.add_mul]
  rw [hL,show target B D W - (B.lift C+B.lift W.val) =
    B.retain D - B.lift C + E by unfold E target; abel]
  exact (rows_add _ _).trans (add_le_add (row_cost _) he)

theorem target_diagonal (B : Blocks n k) {D : Sq n} (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (W : Skew k) : diagCost (target B D W) ≤ 1 := by
  have h : ∀ i, 0 ≤ D i i := fun _ => hd.diag_nonneg
  simp only [diagCost,target_diag B hd W,abs_of_nonneg (h _)]
  exact ht

end Diagonal.Correction
