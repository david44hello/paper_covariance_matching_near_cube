-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OrientationProjection

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace Diagonal.Envelope.Orientation
open Matrix
open Diagonal.Transition.Crossing (total total_nn entry_le row_nn cutoff cutoff_sq)

variable {n k : ℕ} {b L K H : ℝ} {B : Blocks n k} {P : Sq n}

/-- On a retained row we lose only its diagonal. On any other row the
cutoff is at most the length of the row, so we can charge one factor of
the cutoff to the bounded sum of row lengths. -/
theorem loss_row {S : Rect n k} (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hx : ∀ i, length S i ≤ L) (hy : ‖P * S‖ ≤ H) (i : Fin n) :
    (Real.sqrt n)⁻¹ * length ((P - goodRows P) * S) i ≤
      (cutoff n ^ 2 * L + cutoff n * H) * rowLen P i := by
  have hc : 0 ≤ cutoff n := by unfold cutoff; positivity
  rw [← cutoff_sq,add_mul]
  by_cases hi : i ∈ small P
  · have he (j : Fin k) : ((P - goodRows P) * S) i j = P i i * S i j := by
      rw [Matrix.mul_apply,Finset.sum_eq_single i]
      · simp [goodRows,Envelope.erase]
      · intro a _ ha
        simp [goodRows,Envelope.erase,hi,Ne.symm ha]
      · simp
    have he' : length ((P - goodRows P) * S) i = |P i i| * length S i := by
      apply (sq_eq_sq₀ (length_nn _ _) (mul_nonneg (abs_nonneg _) (length_nn _ _))).mp
      rw [length_sq,mul_pow,sq_abs,length_sq]
      simp only [he,mul_pow,Finset.mul_sum]
    rw [he']
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg hc hh) (row_nn P i))
    rw [mul_assoc,mul_comm L]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (entry_le P i i) (hx i) (length_nn S i) (row_nn P i)) (sq_nonneg _)
  · have he : length ((P - goodRows P) * S) i = length (P * S) i := by
      simp [length,Matrix.mul_apply,goodRows,Envelope.erase,hi]
    have hi' : cutoff n ≤ rowLen P i :=
      le_of_not_ge fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [he]
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (sq_nonneg _) hl) (row_nn P i)) ?_
    calc
      _ ≤ cutoff n ^ 2 * H :=
        mul_le_mul_of_nonneg_left ((length_le _ _).trans hy) (sq_nonneg _)
      _ = cutoff n * H * cutoff n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi' (mul_nonneg hc hh)

def compressed (B : Blocks n k) (P : Sq n) := (scaled B)ᵀ * P * B.U

theorem discard_bound (hn : 0 < n) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hx : ∀ i, length (scaled B) i ≤ L) (hy : ‖P * scaled B‖ ≤ H)
    (hk : total P Finset.univ ≤ K) :
    ‖compressed B P - compressed B (goodRows P)‖ ≤
      L * ((cutoff n ^ 2 * L + cutoff n * H) * K) := by
  have hu : B.U = (Real.sqrt n)⁻¹ • scaled B := (inv_smul_smul₀ (by positivity) _).symm
  have hc : 0 ≤ cutoff n := by unfold cutoff; positivity
  let Y := (P - goodRows P) * scaled B
  rw [compressed,compressed,← Matrix.sub_mul,← Matrix.mul_sub,Matrix.mul_assoc,
    hu,Matrix.mul_smul,Matrix.mul_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt n)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (product_rows hx Y) (by positivity)).trans ?_
  rw [mul_left_comm,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hl
  refine (Finset.sum_le_sum fun i _ => loss_row hl hh hx hy i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- Scaled first-order covariance control before compression. -/
theorem gram_bound (hn : 0 < n) (hb : 0 < b) {G D : Sq n}
    (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (he : Real.sqrt n * ‖G + (2*b / Real.sqrt n) • D‖ ≤ 1) :
    Real.sqrt n * ‖G‖ ≤ 1 + 2*b := by
  let r := 2*b / Real.sqrt n
  have hr : 0 ≤ r := by unfold r; positivity
  have hD : ‖r • D‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr ((frob_le_trace hd).trans ht)
  have h : ‖G‖ ≤ ‖G + r • D‖ + ‖r • D‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (G + r • D) (r • D)
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add he ((mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)).trans_eq ?_)
  unfold r
  rw [mul_div_cancel₀ _ (by positivity)]

/-- The linear term of the compressed Gram identity has the prescribed
symmetric part. The quadratic term carries a vanishing factor. -/
theorem compressed_identity (hn : 0 < n) (b : ℝ) {C : Sq k}
    (hu : ∀ j, (B.J j).Nonempty) {G : Sq n} (hg : P + Pᵀ + P * Pᵀ = G) :
    compressed B P + (compressed B P)ᵀ + (2*b) • C =
      (scaled B)ᵀ * (G + (2*b / Real.sqrt n) • B.lift C) * B.U -
      (Real.sqrt n)⁻¹ • (((scaled B)ᵀ * P) * ((scaled B)ᵀ * P)ᵀ) := by
  have ht : (scaled B)ᵀ * Pᵀ * B.U = (compressed B P)ᵀ := by
    simp only [scaled,compressed,transpose_mul,transpose_smul,transpose_transpose,
      Matrix.smul_mul,Matrix.mul_assoc]
  have hc : (scaled B)ᵀ * ((2*b / Real.sqrt n) • B.lift C) * B.U = (2*b) • C := by
    have he : B.Uᵀ * B.lift C * B.U = C := by
      rw [Blocks.lift,← Matrix.mul_assoc,← Matrix.mul_assoc,Blocks.orthonormal hu,Matrix.one_mul,
        Matrix.mul_assoc,Blocks.orthonormal hu,Matrix.mul_one]
    rw [scaled,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      he,smul_smul,mul_div_cancel₀ _ (by positivity)]
  have hq : (Real.sqrt n)⁻¹ • (((scaled B)ᵀ * P) * ((scaled B)ᵀ * P)ᵀ) =
      (scaled B)ᵀ * (P * Pᵀ) * B.U := by
    have he : (Real.sqrt n)⁻¹ • scaled B = B.U := inv_smul_smul₀ (by positivity) _
    rw [transpose_mul,transpose_transpose,← Matrix.mul_smul,← Matrix.mul_smul,he]
    simp only [Matrix.mul_assoc]
  rw [hq,← hg,Matrix.mul_add,Matrix.add_mul,hc,Matrix.mul_add,Matrix.mul_add,
    Matrix.add_mul,Matrix.add_mul,ht]
  unfold compressed
  abel

theorem symmetric_bound (hn : 0 < n) (b : ℝ) {C : Sq k}
    (hu : ∀ j, (B.J j).Nonempty) {G : Sq n} (hg : P + Pᵀ + P * Pᵀ = G)
    (hx : ∀ i, length (scaled B) i ≤ L) (hl : 0 ≤ L)
    (hk : total P Finset.univ ≤ K) :
    ‖compressed B P + (compressed B P)ᵀ + (2*b) • C‖ ≤
      Real.sqrt k * (Real.sqrt n * ‖G + (2*b / Real.sqrt n) • B.lift C‖) * Real.sqrt k +
        (Real.sqrt n)⁻¹ * ((L*K)*(L*K)) := by
  rw [compressed_identity hn b hu hg]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (frobenius_norm_mul _ _) (norm_nonneg _ ) |>.trans_eq ?_)
    rw [frobenius_norm_transpose,scaled,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),norm_U hu]
    ring
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt n)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((frobenius_norm_mul _ _).trans ?_) (by positivity)
    rw [frobenius_norm_transpose]
    have h := left_bound hx hl hk
    exact mul_le_mul h h (norm_nonneg _) ((norm_nonneg _).trans h)

end Diagonal.Envelope.Orientation
