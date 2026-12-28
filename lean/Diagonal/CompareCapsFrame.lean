-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.FrameCorrection
public import Diagonal.CapOrderBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Transition.CompareCaps
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ} {f g : Density n}

theorem ec_le_frame (hf : IsLaw f) {B : Frame n} (hB : Matched f B) :
    ec f ≤ ∫ x in (B '' Q n)ᶜ, f x :=
  ciInf_le (f := fun A : Envelope.Choice f => ∫ x in (A.val '' Q n)ᶜ, f x)
    ⟨0, by rintro _ ⟨A,rfl⟩; exact integral_nonneg hf.nonneg⟩ ⟨B,hB⟩

theorem map_trans (A B : Frame n) (f : Density n) :
    transform (A.trans B) 0 f = transform B 0 (transform A 0 f) := by
  have he : ((A.trans B) : V n →ₗ[ℝ] V n) =
      (B : V n →ₗ[ℝ] V n).comp (A : V n →ₗ[ℝ] V n) := rfl
  funext x
  simp only [transform, he, LinearMap.det_comp, abs_mul, sub_zero,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem ec_map_le (hf : IsLaw f) (A : Frame n) :
    ec f ≤ ec (transform A 0 f) := by
  let _ := (Match.map_law A hf).hasMatch
  apply le_ciInf
  intro B
  have h := ec_le_frame hf (Match.map_matched A.symm B.val hf B.property)
  rw [← Match.escape_pull, LinearEquiv.trans_symm, LinearEquiv.symm_symm, map_trans,
    Match.escape_pull] at h
  exact h

theorem ec_map (hf : IsLaw f) (A : Frame n) :
    ec (transform A 0 f) = ec f := by
  have h := ec_map_le (Match.map_law A hf) A.symm
  rw [show transform A.symm 0 (transform A 0 f) = f from Match.map_cancel A.symm f] at h
  exact le_antisymm h (ec_map_le hf A)

theorem tv_swap (f g : Density n) : tv g f = tv f g := by
  simp only [tv, abs_sub_comm (g _) (f _)]

theorem ec_sub (hf : IsLaw f) (hg : IsLaw g) (hi : Isotropic f) (hj : Isotropic g) :
    ec f - ec g ≤ 2 * tv f g := by
  let _ := hg.hasMatch
  rw [sub_le_comm]
  apply le_ciInf
  intro B
  have hB := (matched_iff hi B.val).mpr ((matched_iff hj _).mp B.property)
  have hm := (le_abs_self _).trans (Envelope.mass_close hf hg (B.val '' Q n)ᶜ)
  linarith only [hm, ec_le_frame hf hB]

/-- Whiten separately. The matched cubes of the two resulting laws are
indexed by exactly the same orthogonal frames. -/
theorem ec_white (hf : IsLaw f) (hg : IsLaw g) {A B : Frame n}
    (ha : Matched f A) (hb : Matched g B) :
    |ec f - ec g| ≤ 2 * (tv f (cube n) + tv g (cube n) +
      tv (cube n) (reference (B.symm.trans A))) := by
  let F := transform A.symm 0 f
  let H := transform B.symm 0 g
  have hF := Match.map_law A.symm hf
  have hH := Match.map_law B.symm hg
  have hi := Match.isotropic_pull hf ha
  have hj := Match.isotropic_pull hg hb
  have he : |ec F - ec H| ≤ 2 * tv F H := by
    rw [abs_sub_le_iff]
    exact ⟨ec_sub hF hH hi hj, (ec_sub hH hF hj hi).trans_eq (by rw [tv_swap])⟩
  rw [← ec_map hf A.symm, ← ec_map hg B.symm]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h1 := Match.tv_triangle hF (reference_isLaw A.symm) hH
  have h2 := Match.tv_triangle (reference_isLaw A.symm) (reference_isLaw B.symm) hH
  have h3 : tv F (reference A.symm) = tv f (cube n) := by
    unfold F; rw [reference_transform, Match.map_tv]
  have h4 : tv (reference B.symm) H = tv g (cube n) := by
    unfold H; rw [tv_swap, reference_transform, Match.map_tv]
  have h5 : tv (reference A.symm) (reference B.symm) =
      tv (cube n) (reference (B.symm.trans A)) := by
    rw [reference_transform A.symm, CapOrder.tv_map, LinearEquiv.symm_symm]
  exact h1.trans ((add_le_add le_rfl h2).trans_eq (by
    change tv F _ + (tv _ _ + tv _ H) = _
    rw [h3,h4,h5]; ring))

/-- A right division by a frame sufficiently close to the identity costs
at most a factor of two in Frobenius norm. -/
theorem relative_frame (A B : Frame n) (hb : ‖mat B - 1‖ ≤ 1/2) :
    ‖mat (B.symm.trans A) - 1‖ ≤ 2 * ‖mat A - mat B‖ := by
  have ht : ‖(mat B)ᵀ - 1‖ ≤ 1/2 := by
    rw [← transpose_one, ← transpose_sub, Correction.transpose_norm]
    exact hb
  let X := mat (B.symm.trans A) - 1
  have h := (Correction.close_mul ht Xᵀ).2
  rw [← transpose_mul, Correction.transpose_norm, Correction.transpose_norm] at h
  have hx : X * mat B = mat A - mat B := by
    unfold X
    rw [Correction.trans_mat, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Correction.cancel_left, Matrix.mul_one]
  rwa [hx] at h

/-- A dimension-explicit comparison valid even when the transition
scale tends to zero. -/
theorem ec_bound (hn : 0 < n) (hf : IsLaw f) (hg : IsLaw g)
    (hs : ‖(3:ℝ) • cov g - 1‖ ≤ 1/2) :
    |ec f - ec g| ≤ 2 * (tv f (cube n) + tv g (cube n) +
      64 * (Real.sqrt n * ‖(3:ℝ) • cov f - (3:ℝ) • cov g‖)) := by
  obtain ⟨B,hb,hB⟩ := Match.match_by_sqrt hg
  have hsmall : ‖mat B - 1‖ ≤ 1/2 := by
    rw [← Correction.mv_frob]
    exact hB.trans ((Correction.mv_frob _).le.trans hs)
  obtain ⟨A,ha,hA⟩ := Correction.frame hf (Envelope.identityFrame n) B hsmall
  have hi : mat (Envelope.identityFrame n).symm = 1 := LinearMap.toMatrix'_id
  rw [Envelope.identity_cov, ← reference_cov, hb, Envelope.perturb, hi,
    Matrix.one_mul, sub_sub_sub_cancel_right] at hA
  refine (ec_white hf hg ha hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by norm_num))
  refine (Match.row_estimate hn _).trans (mul_le_mul_of_nonneg_left
    (Match.row_cost _) (by norm_num) |>.trans ?_)
  rw [Correction.mv_frob]
  have h := (relative_frame A B hsmall).trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Diagonal.Transition.CompareCaps
