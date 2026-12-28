-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompressionCells
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Compression
open Envelope Matrix
open scoped Matrix.Norms.Frobenius
variable {n r k : ℕ} {ε : ℝ}

/-- Assign the minimum-energy row to the entire block. This bounds the
new factor norm without enlarging the within-block approximation error. -/
theorem representatives {B : Blocks n k} {X : Factor n r}
    (hn : 0 < n) (he : 0 < ε) (hx : ‖X‖ ≤ 1) (hc : Close B X ε)
    (hb : ∀ a, (B.J a).Nonempty) :
    ∃ Y : Factor k r, ‖Y‖ ≤ 1 ∧ ‖mask B X - B.U * Y‖ ≤ ε := by
  classical
  choose p hp hmin using fun a => (B.J a).exists_min_image
    (fun i => ∑ j, X i j ^ 2) (hb a)
  let Y : Factor k r := Matrix.of fun a j => Real.sqrt (B.J a).card * X (p a) j
  have onRow (a i) (hi : i ∈ B.J a) (j) : (B.U * Y) i j = X (p a) j := by
    rw [Matrix.mul_apply,Finset.sum_eq_single a]
    · have hpos : 0 < ((B.J a).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hb a)
      simp only [Blocks.U,Y,Matrix.of_apply,ite_eq_left hi]
      exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hpos).ne' _
    · intro b _ hba
      have h : i ∉ B.J b := Finset.disjoint_left.mp (B.disjoint hba.symm) hi
      simp [Blocks.U,h]
    · simp
  have off (i) (hi : ¬ ∃ a, i ∈ B.J a) (j) : (B.U * Y) i j = 0 := by
    push Not at hi
    simp [Matrix.mul_apply,Blocks.U,hi]
  refine ⟨Y,?_,?_⟩
  · rw [← iso hb Y]
    refine le_trans ?_ hx
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq,norm_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : ∃ a, i ∈ B.J a
    · obtain ⟨a,hi⟩ := h
      simp_rw [onRow a i hi]
      exact hmin a i hi
    simp only [off i h,sq,zero_mul,Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply le_of_sq_le_sq _ he.le
  rw [norm_sq]
  have hn' : 0 < (n:ℝ) := by positivity
  calc
    _ ≤ ∑ _i : Fin n, ε^2 / n := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : ∃ a, i ∈ B.J a
      · obtain ⟨a,hi⟩ := h
        simp only [Matrix.sub_apply,mask,Matrix.of_apply,ite_eq_left (show ∃ a, i ∈ B.J a from ⟨a,hi⟩),
          onRow a i hi]
        exact hc a i (p a) hi (hp a)
      simp [mask,h,off i h,div_nonneg (sq_nonneg ε) hn'.le]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne']

end Diagonal.Compression
