-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PredictionLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Correction
open Envelope
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ} {f : Density n}

theorem transpose_norm (P : Sq n) : ‖Pᵀ‖ = ‖P‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frob_sq,frob_sq,Finset.sum_comm]
  rfl

theorem close_mul {B : Sq n} (hb : ‖B - 1‖ ≤ 1/2) (X : Sq n) :
    ‖B * X‖ ≤ 2 * ‖X‖ ∧ ‖X‖ ≤ 2 * ‖B * X‖ := by
  have h := (norm_mul_le (B-1) X).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [Matrix.sub_mul,Matrix.one_mul] at h
  have hr := norm_sub_norm_le (B*X) X
  have hl := norm_sub_norm_le X (B*X)
  rw [norm_sub_rev] at hl
  constructor <;> linarith only [h,hr,hl,norm_nonneg X]

theorem conjugate {B : Sq n} (hb : ‖B - 1‖ ≤ 1/2) (X : Sq n) :
    ‖X‖ ≤ 4 * ‖B * X * Bᵀ‖ := by
  have h1 := (close_mul hb X).2
  have h2 := (close_mul hb (B*X)ᵀ).2
  rw [transpose_norm,← transpose_norm (B * (B*X)ᵀ),transpose_mul,transpose_transpose] at h2
  linarith

theorem trans_mat (T A : Frame n) : mat (T.trans A) = mat A * mat T := by
  unfold mat
  rw [← LinearMap.toMatrix'_comp]
  rfl

theorem cancel (T : Frame n) : mat T * mat T.symm = 1 := by
  rw [← trans_mat]
  have he : T.symm.trans T = LinearEquiv.refl ℝ (V n) := by ext; simp
  rw [he]
  exact LinearMap.toMatrix'_id

theorem cancel_left (T : Frame n) : mat T.symm * mat T = 1 := cancel T.symm

theorem correction_identity (T B : Frame n) (f : Density n) :
    mat B * (normalizedCov f (B.trans T) - 1) * (mat B)ᵀ =
    normalizedCov f T - mat B * (mat B)ᵀ := by
  rw [normalizedCov,normalizedCov,LinearEquiv.trans_symm,trans_mat,transpose_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
  simp only [← Matrix.mul_assoc,cancel,Matrix.one_mul]
  rw [Matrix.mul_assoc _ (mat B.symm)ᵀ,← transpose_mul,cancel,transpose_one,Matrix.mul_one]

theorem mv_frob (X : Sq n) : Match.frob X = ‖X‖ :=
  (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    ((Match.frob_sq _).trans (frob_sq _).symm)

/-- First compare the prescribed frame with the correct covariance, then
correct it by a square root in its own coordinates. -/
theorem frame (hf : IsLaw f) (T B : Frame n) (hb : ‖mat B - 1‖ ≤ 1/2) :
    ∃ A : Frame n, Matched f A ∧ ‖perturb T A - (mat B - 1)‖ ≤
      8 * ‖normalizedCov f T - mat B * (mat B)ᵀ‖ := by
  let S := B.trans T
  let g := transform S.symm 0 f
  obtain ⟨U,hu,he⟩ := Match.match_by_sqrt (Match.map_law S.symm hf)
  refine ⟨U.trans S,Match.map_matched S U hf hu,?_⟩
  have hid : perturb T (U.trans S) - (mat B - 1) = mat B * (mat U - 1) := by
    unfold perturb S
    rw [trans_mat,trans_mat,← Matrix.mul_assoc,← Matrix.mul_assoc,cancel_left,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one]
    abel
  have he' : ‖mat U - 1‖ ≤ ‖normalizedCov f S - 1‖ := by
    rw [Prediction.normalized hf,← mv_frob,← mv_frob]
    exact he
  rw [hid,← correction_identity]
  have hh := conjugate hb (normalizedCov f S - 1)
  exact (close_mul hb _).1.trans (by
    change 2 * ‖mat U - 1‖ ≤ 8 * ‖mat B * (normalizedCov f S - 1) * (mat B)ᵀ‖
    linarith only [he',hh])

theorem perturbation (hf : IsLaw f) (T : Frame n) (P : Sq n) (hp : ‖P‖ ≤ 1/2) :
    ∃ A : Frame n, Matched f A ∧ ‖perturb T A - P‖ ≤
      8 * (‖normalizedCov f T - 1 - (P + Pᵀ)‖ + ‖P‖^2) := by
  have hi : IsUnit (P+1) := by
    have hh : ‖-P‖ < 1 := by rw [norm_neg]; linarith
    simpa [sub_neg_eq_add,add_comm] using (Units.oneSub (-P) hh).isUnit
  let B := (P+1).toLinearEquiv' hi.invertible
  have hb : mat B = P+1 := Matrix.toMatrix'_mulVecLin _
  obtain ⟨A,ha,he⟩ := frame hf T B (by rwa [hb,add_sub_cancel_right])
  rw [hb,add_sub_cancel_right] at he
  refine ⟨A,ha,he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  have hid : normalizedCov f T - (P+1)*(P+1)ᵀ =
      normalizedCov f T - 1 - (P + Pᵀ) - P*Pᵀ := by
    rw [transpose_add,transpose_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
    abel
  rw [hid]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans_eq
    (by rw [transpose_norm,sq])))

end Diagonal.Correction
