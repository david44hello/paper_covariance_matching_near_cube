-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Transition
public import Diagonal.EnvelopeFrame

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open LogConcaveEntropy278.Affine (mat)

variable {n : ℕ} {K : Set (V n)} {f : Density n}

theorem body_entropy (hk : Body K) :
    -(∫ x, uniform K x * Real.log (uniform K x)) = Real.log (volume.real K) := by
  have h : (fun x => uniform K x * Real.log (uniform K x)) =
      fun x => uniform K x * Real.log (volume.real K)⁻¹ := by
    funext x
    by_cases hx : x ∈ K <;> simp [uniform, hx]
  rw [h, integral_mul_const, hk.isLaw.mass, one_mul, Real.log_inv, neg_neg]

theorem isotropic_det (hi : Isotropic f) : (cov f).det = ((3:ℝ)^n)⁻¹ := by
  have h := congrArg Matrix.det (show (3:ℝ) • cov f = 1 from hi)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one] at h
  exact (eq_inv_of_mul_eq_one_right h)

theorem volume_ratio (hk : Body K) (hi : Isotropic (uniform K)) :
    Real.exp (G (uniform K) / 2) = volume.real K / 2 ^ n := by
  rw [G, body_entropy hk, isotropic_det hi, Real.log_inv, Real.log_pow,
    show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  rw [← Real.exp_log (div_pos hk.volume_pos (show 0 < (2:ℝ)^n by positivity)),
    Real.log_div hk.volume_pos.ne' (by positivity), Real.log_pow]
  congr 1
  ring

theorem orth_volume (A : Frame n) (ha : Orthogonal A) :
    volume.real (A '' Q n) = 2 ^ n := by
  have h := congrArg Matrix.det (show mat A * (mat A).transpose = 1 from ha)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have ht : |(mat A).det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sq, h, Real.sqrt_one]
  rw [Envelope.vol_frame, ht, one_mul]

theorem overlap_one (hk : Body K) (hi : Isotropic (uniform K))
    (A : Frame n) (ha : Orthogonal A) :
    1 - tv (uniform K) (reference A) =
      min 1 (Real.exp (G (uniform K) / 2)) * survival (uniform K) A := by
  let S := A '' Q n
  let r := volume.real K / 2 ^ n
  have hv := hk.volume_pos
  have hS : volume.real S = 2 ^ n := orth_volume A ha
  have he : r * (volume.real K)⁻¹ = (volume.real S)⁻¹ := by
    unfold r
    rw [hS]
    field_simp
  have hm (x : V n) :
      min (uniform K x) (reference A x) = min 1 r * S.indicator (uniform K) x := by
    change min (uniform K x) (uniform S x) = _
    by_cases hx : x ∈ K
    · by_cases hy : x ∈ S
      · simp only [uniform, indicator_of_mem hy, indicator_of_mem hx,
          min_mul_of_nonneg _ _ (inv_nonneg.mpr hv.le), he, one_mul]
      · simp [uniform, hx, hy, hv.le]
    · by_cases hy : x ∈ S <;> simp [uniform, hx, hy, hS]
  rw [tv_overlap hk.isLaw (reference_isLaw A), sub_sub_cancel, volume_ratio hk hi,
    survival, ← integral_indicator (Envelope.img_meas A), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hm)

theorem survival_le_one (hf : IsLaw f) (A : Frame n) : survival f A ≤ 1 :=
  (setIntegral_le_integral hf.integrable (Eventually.of_forall hf.nonneg)).trans_eq hf.mass

theorem survival_le_best (hf : IsLaw f) (A : Frame n) (ha : Orthogonal A) :
    survival f A ≤ bestSurvival f :=
  le_ciSup (f := fun B : {B : Frame n // Orthogonal B} => survival f B.val)
    ⟨1, by rintro _ ⟨B,rfl⟩; exact survival_le_one hf _⟩ ⟨A,ha⟩

theorem orth_nonempty (hf : IsLaw f) (hi : Isotropic f) :
    Nonempty {A : Frame n // Orthogonal A} := by
  obtain ⟨A,hA⟩ := hf.hasMatch
  exact ⟨A, (matched_iff hi A).mp hA⟩

/-- Exact finite-dimensional overlap identity of Proposition 14.1 for the uniform
law on a convex body with covariance one third of the identity. -/
theorem matched_overlap (hk : Body K) (hi : Isotropic (uniform K)) :
    1 - dc (uniform K) =
      min 1 (Real.exp (G (uniform K) / 2)) * bestSurvival (uniform K) := by
  let f := uniform K
  let c := min 1 (Real.exp (G f / 2))
  have hc : 0 < c := lt_min zero_lt_one (Real.exp_pos _)
  let := hk.isLaw.hasMatch
  let := orth_nonempty hk.isLaw hi
  change 1 - dc f = c * bestSurvival f
  apply le_antisymm
  · rw [sub_le_comm]
    apply le_ciInf
    intro A
    have hA := (matched_iff hi A.val).mp A.property
    have h : 1 - tv f (reference A.val) = c * survival f A.val := overlap_one hk hi _ hA
    exact sub_le_comm.mp (h.le.trans
      (mul_le_mul_of_nonneg_left (survival_le_best hk.isLaw A.val hA) hc.le))
  · rw [mul_comm, ← le_div_iff₀ hc]
    apply ciSup_le
    intro A
    rw [le_div_iff₀ hc, mul_comm]
    have hA := (matched_iff hi A.val).mpr A.property
    have h : 1 - tv f (reference A.val) = c * survival f A.val := overlap_one hk hi _ A.property
    rw [← h]
    exact sub_le_sub_left (ciInf_le (show BddBelow (range fun B : {B : Frame n // Matched f B} =>
      tv f (reference B.val)) from ⟨0, by rintro _ ⟨B,rfl⟩; exact tv_nonneg _ _⟩) ⟨A.val,hA⟩) _

end Transition
end Diagonal
