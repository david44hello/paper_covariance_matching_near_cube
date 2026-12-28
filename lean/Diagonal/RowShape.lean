-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.RotateRows
public import Diagonal.Rigidity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Shape
open Envelope
variable {n : ℕ} {D U : Sq n} {w p : V n}

def size (p : V n) (D : Sq n) := ∑ i, Real.sqrt (p i) * rowLen D i

def signed (p u : V n) := fun i => if 0 ≤ u i then Real.sqrt (p i) else -Real.sqrt (p i)

theorem size_sq (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) (D : Sq n) :
    size p D ^ 2 ≤ ‖D‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i)) (rowLen D)
  simp only [Real.sq_sqrt (hp _),Correction.row_sq,← frob_sq] at h
  exact h.trans (mul_le_of_le_one_left (sq_nonneg _) ht)

theorem col_sq (hU : Uᵀ * U = 1) (i : Fin n) : ∑ j, U j i ^ 2 = 1 := by
  have h := congrArg (fun T : Sq n => T i i) hU
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,pow_two] using h

theorem row_spectrum (hU : U * Uᵀ = 1) (he : D * U = U * diagonal w) (i : Fin n) :
    rowLen D i = Real.sqrt (∑ j, (w j * U i j)^2) := by
  have h := rotated_sum_sq Uᵀ (by rwa [transpose_transpose]) (D i)
  have hi (j) : (Uᵀ *ᵥ D i) j = w j * U i j := by
    rw [mulVec_transpose]
    change (D * U) i j = _
    rw [he,mul_diagonal,mul_comm]
  simp only [hi] at h
  rw [rowLen,h]

theorem quadratic_spectrum (hU : U * Uᵀ = 1) (he : D * U = U * diagonal w) (v : V n) :
    v ⬝ᵥ (D *ᵥ v) = ∑ j, w j * (∑ i, v i * U i j)^2 := by
  have heq : D = U * diagonal w * Uᵀ := by rw [← he,Matrix.mul_assoc,hU,Matrix.mul_one]
  rw [heq,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]
  simp only [mulVec_diagonal,dotProduct,vecMul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem size_top {a : Fin n} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1)
    (hU : U * Uᵀ = 1) (hu : Uᵀ * U = 1) (he : D * U = U * diagonal w) :
    size p D ≤ w a * (∑ i, Real.sqrt (p i) * |U i a|) + (1 - w a) := by
  let r := fun i => Real.sqrt (∑ j ∈ Finset.univ.erase a, (w j * U i j)^2)
  have htail : (∑ i, Real.sqrt (p i)*r i) ≤ 1 - w a := by
    have hs' := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a)
    have hnn := Finset.sum_nonneg (s := Finset.univ.erase a) (f := w) (fun j _ => hw j)
    have hb : (∑ j ∈ Finset.univ.erase a, w j) ≤ 1 - w a := by linarith
    refine le_trans ?_ hb
    apply le_of_sq_le_sq _ hnn
    have hi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i)) r
    have hr : ∑ i, r i ^ 2 = ∑ j ∈ Finset.univ.erase a, w j ^ 2 := by
      have ht (i) : r i ^ 2 = ∑ j ∈ Finset.univ.erase a, (w j * U i j)^2 :=
        Real.sq_sqrt (by positivity)
      simp only [ht]
      rw [Finset.sum_comm]
      simp only [mul_pow,← Finset.mul_sum,col_sq hu,mul_one]
    simp only [Real.sq_sqrt (hp _),hr] at hi
    exact hi.trans ((mul_le_of_le_one_left (by positivity) ht).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hw i)))
  refine le_trans ?_ (add_le_add le_rfl htail)
  rw [size, Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (w a),← mul_add,row_spectrum hU he]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have ha := hw a
  unfold r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),add_sq,Real.sq_sqrt (by positivity)]
  simp only [mul_pow,sq_abs]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

/-- A large weighted row sum forces one signed direction to carry
most of a trace-one positive matrix. No normalization of p is needed. -/
theorem signed_value (hn : 0 < n) (hd : D.PosSemidef) (hs : D.trace ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) :
    ∃ v : V n, (∀ i, |v i| = Real.sqrt (p i)) ∧ 4*size p D - 3 ≤ v ⬝ᵥ (D *ᵥ v) := by
  obtain ⟨U,w,hU,hu,he,hw,ht'⟩ := psd_eigenbasis hd
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ w ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have ha' := RankOne.sum_sq_le_top a hw (fun j => ha j (Finset.mem_univ j)) (ht'.le.trans hs)
  rw [← frob_diag (isHermitian_iff_isSymm.mp hd.1).eq hU hu he] at ha'
  have h1 := (size_sq hp ht D).trans ha'
  let v := signed p (fun i => U i a)
  refine ⟨v,fun i => ?_,?_⟩
  · unfold v signed
    split <;> simp [Real.sqrt_nonneg]
  let c := ∑ i, Real.sqrt (p i) * |U i a|
  have heq : (∑ i, v i * U i a) = c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v signed
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (not_le.mp h)]; ring
  have h2 : size p D ≤ w a * c + (1-w a) :=
    size_top hw (ht'.le.trans hs) hp ht hU hu he
  rw [quadratic_spectrum hU he]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => w j * (∑ i, v i * U i j)^2)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ a))
  rw [heq]
  linarith only [h1,h2,sq_nonneg (size p D-1),mul_nonneg (hw a) (sq_nonneg (c-1))]

end Diagonal.Shape
