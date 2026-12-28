-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapBody
public import Diagonal.EnvelopeCaps
public import Diagonal.MatchAffine

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ} {f : Density n}

open scoped MatrixOrder in
theorem inverse_square_root (hf : IsLaw f) :
    ∃ A : Frame n, (mat A).PosDef ∧ mat A * ((3:ℝ) • cov f) * mat A = 1 := by
  let M := (3 : ℝ) • cov f
  have hp : M.PosDef := hf.cov_posDef.smul (by norm_num : (0:ℝ) < 3)
  have hm : 0 ≤ M := by
    change (M-0).PosSemidef
    rw [sub_zero]
    exact hp.posSemidef
  let B := CFC.sqrt M
  have hb : B.PosSemidef := by
    have h : 0 ≤ B := CFC.sqrt_nonneg _
    change (B-0).PosSemidef at h
    rwa [sub_zero] at h
  have he : B*B = M := CFC.sqrt_mul_sqrt_self _ hm
  have hu : IsUnit B := by
    apply ((Commute.refl B).isUnit_mul_iff.mp ?_).1
    rw [he]
    exact hp.isUnit
  have hi := (hb.posDef_iff_isUnit.mpr hu).inv
  let A := (B⁻¹).toLinearEquiv' hi.isUnit.invertible
  have ha : mat A = B⁻¹ := Matrix.toMatrix'_mulVecLin _
  have hd := B.isUnit_iff_isUnit_det.mp hu
  refine ⟨A, ha.symm ▸ hi, ?_⟩
  change mat A * M * mat A = 1
  rw [ha, ← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hd,
    Matrix.one_mul, Matrix.mul_nonsing_inv B hd]

def axis (n : ℕ) : V n := fun _ => (Real.sqrt n)⁻¹

theorem axis_unit (hn : 0 < n) : axis n ⬝ᵥ axis n = 1 := by
  simp only [axis, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity)

theorem axis_apply (x : V n) : axis n ⬝ᵥ x = diagProj x := by
  simp only [axis, dotProduct, diagProj, ← Finset.mul_sum, div_eq_inv_mul]

/-- Existence of cuts and positive definite normalizing frames for every
eventually positive null sequence in the statement of Theorem 13.1. -/
theorem make_family {a : ℕ → ℝ} (ha : small a) :
    ∃ (t : ℕ → ℝ) (A : Basis) (f : Family), TwoCapFamily a t A f := by
  have ht (n : ℕ) : ∃ t : ℝ, 0 < t ∧
      (0 < n → a n ∈ Ioo (0:ℝ) 1 →
        (∫ x in {x : V n | t < |diagProj x|}, cube n x) = a n) := by
    by_cases h : 0 < n ∧ a n ∈ Ioo (0:ℝ) 1
    · obtain ⟨t,ht,he⟩ := Envelope.threshold (axis_unit h.1) h.2.1.le h.2.2
      refine ⟨t,ht,fun _ _ => ?_⟩
      simpa only [Envelope.tail, axis_apply] using he
    exact ⟨1,zero_lt_one,fun hn hm => (h ⟨hn,hm⟩).elim⟩
  choose t hpos he using ht
  choose A hA hw using fun n => inverse_square_root (caps_body n (hpos n)).1.isLaw
  refine ⟨t,A,fun n => uniform (A n '' twoCaps n (t n)), ?_⟩
  filter_upwards [ha.1, eventually_gt_atTop 0] with n h hn
  exact ⟨hpos n,he n hn h,hA n,hw n,rfl⟩

theorem cap_symmetry {a t : ℕ → ℝ} {A : Basis} {f : Family} (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, IsLaw (f n) ∧ Centered (f n) ∧ Isotropic (f n) := by
  obtain ⟨hs,hg⟩ := cap_law h
  filter_upwards [hs,hg] with n hn h'
  obtain ⟨K,hK,hf⟩ := hn
  exact ⟨h'.1, hf.symm ▸ Envelope.sym_center hK, h'.2.1⟩

end Transition
end Diagonal
