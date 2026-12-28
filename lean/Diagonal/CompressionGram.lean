-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBlocks
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Compression
open Envelope Matrix
open scoped Matrix.Norms.Frobenius
variable {n r k : ℕ} {ε : ℝ}

/-! Rectangular factors in the Frobenius norm. -/

abbrev Factor (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ

theorem norm_sq (X : Factor n r) : ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [frobenius_norm_def, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem trace_gram (X : Factor n r) : (X * Xᵀ).trace = ‖X‖ ^ 2 := by
  rw [norm_sq]
  simp [trace,Matrix.mul_apply,pow_two]

theorem gram_psd (X : Factor n r) : (X * Xᵀ).PosSemidef := by
  simpa using Matrix.posSemidef_self_mul_conjTranspose X

theorem gram_dist {X Y : Factor n r} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖X * Xᵀ - Y * Yᵀ‖ ≤ 2 * ‖X - Y‖ := by
  have he : X * Xᵀ - Y * Yᵀ = (X - Y) * Xᵀ + Y * (X - Y)ᵀ := by
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((frobenius_norm_mul _ _).trans ?_) ((frobenius_norm_mul _ _).trans ?_))
  · rw [frobenius_norm_transpose]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  rw [frobenius_norm_transpose]
  exact mul_le_of_le_one_left (norm_nonneg _) hy

theorem iso {B : Blocks n k} (hb : ∀ i, (B.J i).Nonempty) (X : Factor k r) :
    ‖B.U * X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← trace_gram,← trace_gram,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B.U,
    trace_mul_cycle,Blocks.orthonormal hb,Matrix.one_mul]

def mask (B : Blocks n k) (X : Factor n r) : Factor n r :=
  Matrix.of fun i j => if ∃ a, i ∈ B.J a then X i j else 0

theorem mask_le (B : Blocks n k) (X : Factor n r) : ‖mask B X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq,norm_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : ∃ a, i ∈ B.J a <;> simp [mask,h,sq_nonneg]

theorem mask_gram (B : Blocks n k) (X : Factor n r) :
    B.retain (X * Xᵀ) = mask B X * (mask B X)ᵀ := by
  ext i j
  by_cases hi : ∃ a, i ∈ B.J a <;> by_cases hj : ∃ a, j ∈ B.J a <;>
    simp [Blocks.retain,mask,Matrix.mul_apply,hi,hj]

theorem retain_dist (B : Blocks n k) (A D : Sq n) :
    ‖B.retain A - B.retain D‖ ≤ ‖A - D‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq,norm_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : ∃ a, i ∈ B.J a <;> by_cases hj : ∃ a, j ∈ B.J a <;>
    simp [Blocks.retain,hi,hj,sq_nonneg]

theorem residual {B : Blocks n k} (hb : ∀ i, (B.J i).Nonempty)
    {X : Factor n r} {Y : Factor k r} {A : Sq n}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ha : ‖A - X * Xᵀ‖ ≤ ε) :
    ‖B.retain A - B.lift (Y * Yᵀ)‖ ≤ ε + 2 * ‖mask B X - B.U * Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.retain (X * Xᵀ)) _).trans
    (add_le_add ((retain_dist _ _ _).trans ha) ?_)
  have h := gram_dist ((mask_le B X).trans hx) ((iso hb Y).trans_le hy)
  rw [mask_gram,Blocks.lift]
  simpa only [transpose_mul,Matrix.mul_assoc] using h

end Diagonal.Compression
