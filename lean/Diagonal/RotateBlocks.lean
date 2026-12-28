-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.FrameCorrection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Correction
open Envelope
variable {n k : ℕ} (B : Blocks n k)

def retained (B : Blocks n k) (i : Fin n) := ∃ a, i ∈ B.J a

open Classical in
def omitted (B : Blocks n k) : Finset (Fin n) := Finset.univ.filter fun i => ¬retained B i

open Classical in
/-- Skew correction making the retained rows zero on the omitted columns. -/
def mixed (B : Blocks n k) (D : Sq n) : Sq n := Matrix.of fun i j =>
  if retained B i ∧ ¬retained B j then -D i j else
    if ¬retained B i ∧ retained B j then D i j else 0

def target (B : Blocks n k) (D : Sq n) (W : Skew k) := D + mixed B D + B.lift W.val

theorem mixed_skew {D : Sq n} (hd : D.PosSemidef) : (mixed B D)ᵀ = -mixed B D := by
  have he := (Matrix.isHermitian_iff_isSymm.mp hd.isHermitian).eq
  ext i j
  have h : D j i = D i j := congrArg (fun X : Sq n => X i j) he
  by_cases hi : retained B i <;> by_cases hj : retained B j <;> simp [mixed,hi,hj,h]

theorem lift_skew (W : Skew k) : (B.lift W.val)ᵀ = -B.lift W.val := by
  rw [Blocks.lift,transpose_mul,transpose_mul,transpose_transpose,W.property,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]

theorem target_sym {D : Sq n} (hd : D.PosSemidef) (W : Skew k) :
    target B D W + (target B D W)ᵀ = D+D := by
  rw [target,transpose_add,transpose_add,(Matrix.isHermitian_iff_isSymm.mp hd.isHermitian).eq,
    mixed_skew B hd,lift_skew]
  abel

theorem target_diag {D : Sq n} (hd : D.PosSemidef) (W : Skew k) (i : Fin n) :
    target B D W i i = D i i := by
  have hh := congrArg (fun A : Sq n => A i i) (target_sym B hd W)
  simp only [Matrix.add_apply,Matrix.transpose_apply] at hh
  linarith only [hh]

theorem target_row {i : Fin n} (hi : retained B i) (D : Sq n) (W : Skew k) :
    ∀ j, target B D W i j = (B.retain D + B.lift W.val) i j := by
  intro j
  by_cases hj : retained B j <;> unfold retained at hi hj <;>
    simp [target,Blocks.retain,mixed,retained,hi,hj,-not_exists]

theorem mixed_norm (D : Sq n) : ‖mixed B D‖ ≤ ‖D‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq,frob_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : retained B i <;> by_cases hj : retained B j <;>
    simp [mixed,hi,hj,sq_nonneg]

theorem norm_trace (D : Sq n) : ‖D‖^2 = (D * Dᵀ).trace := by
  rw [frob_sq]
  simp [trace,Matrix.mul_apply,pow_two]

theorem lift_norm (hB : ∀ j, (B.J j).Nonempty) (W : Sq k) : ‖B.lift W‖ = ‖W‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := Blocks.orthonormal hB
  rw [norm_trace,norm_trace,Blocks.lift,transpose_mul,transpose_mul,transpose_transpose]
  have hid : B.U * W * B.Uᵀ * (B.U * (Wᵀ * B.Uᵀ)) = B.U * (W*Wᵀ) * B.Uᵀ := by
    rw [Matrix.mul_assoc (B.U * W),← Matrix.mul_assoc B.Uᵀ,h,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [hid,trace_mul_cycle,h,Matrix.one_mul]

theorem target_norm (hB : ∀ j, (B.J j).Nonempty) {D : Sq n} (hd : D.PosSemidef)
    (ht : D.trace ≤ 1) (W : Skew k) : ‖target B D W‖ ≤ 2 + ‖W.val‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (lift_norm B hB _).le)
  have h := (frob_le_trace hd).trans ht
  exact (norm_add_le _ _).trans (by linarith only [h,mixed_norm B D])

theorem omitted_card :
    ((omitted B).card:ℝ) = n - ∑ j, ((B.J j).card:ℝ) := by
  classical
  let S := Finset.univ.biUnion B.J
  have he : omitted B = Finset.univ \ S := by
    ext i
    simp [omitted,S,retained]
  have hc : S.card = ∑ j, (B.J j).card :=
    Finset.card_biUnion (fun _ _ _ _ hj => B.disjoint hj)
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Nat.cast_sub
    (Finset.card_le_card (Finset.subset_univ S)),Finset.card_univ,Fintype.card_fin,hc,Nat.cast_sum]

theorem omitted_proportion (hn : 0 < n) :
    ((omitted B).card:ℝ) / n = 1 - ∑ j, B.propn j := by
  simp only [Blocks.propn,← Finset.sum_div,omitted_card,sub_div,
    div_self (by positivity : (n:ℝ) ≠ 0)]

end Diagonal.Correction
