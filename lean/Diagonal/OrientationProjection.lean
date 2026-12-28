-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeOrient
public import Diagonal.EnvelopePartition
public import Diagonal.CrossingOrient

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace Diagonal.Envelope.Orientation
open Matrix
open Diagonal.Transition.Crossing (total total_nn entry_le row_nn cutoff cutoff_sq)

variable {n k l : ℕ} {b L K H : ℝ}

def length (X : Rect n k) (i : Fin n) := Real.sqrt (∑ j, X i j ^ 2)
def scaled (B : Blocks n k) := Real.sqrt n • B.U

theorem length_nn (X : Rect n k) (i : Fin n) : 0 ≤ length X i := Real.sqrt_nonneg _

theorem length_sq (X : Rect n k) (i : Fin n) : length X i ^ 2 = ∑ j, X i j ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rect_sq (X : Rect n k) : ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [frobenius_norm_def, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

theorem length_le (X : Rect n k) (i : Fin n) : length X i ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [length_sq,rect_sq]
  exact Finset.single_le_sum (f := fun i => ∑ j, X i j ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ _)

theorem norm_total (P : Sq n) : ‖P‖ ≤ total P Finset.univ := by
  apply le_of_sq_le_sq _ (total_nn _ _)
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := rowLen P) (fun _ _ => row_nn _ _))
  change ‖P‖ ^ 2 ≤ ∑ i, length P i ^ 2
  simp [frob_sq,length_sq]

theorem norm_U {B : Blocks n k} (h : ∀ i, (B.J i).Nonempty) :
    ‖B.U‖ = Real.sqrt k := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),← frobenius_norm_transpose]
  have he : ‖B.Uᵀ‖ ^ 2 = (B.Uᵀ * B.U).trace := by
    rw [rect_sq]
    simp [trace,Matrix.mul_apply,pow_two]
  rw [he,Blocks.orthonormal h]
  simp

/-- Positive limiting block proportions bound each row of the scaled
indicator matrix, uniformly along the whole sequence. -/
theorem scaled_bound {M : GaussianModel} {B : ∀ n, Blocks n M.k} (h : ExactBlocks M B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ i, length (scaled (B n)) i ≤ L := by
  let c (j : Fin M.k) := (Real.sqrt (M.p j / 2))⁻¹
  have hc (j) : 0 ≤ c j := by unfold c; positivity
  have hp : ∀ᶠ n in atTop, ∀ j, M.p j / 2 ≤ (B n).propn j :=
    eventually_all.mpr fun j => (h.2 j).eventually_const_le (half_lt_self (M.positive j))
  refine ⟨∑ j, c j,Finset.sum_nonneg fun j _ => hc j,?_⟩
  filter_upwards [hp] with n hn i
  have he (j) : |scaled (B n) i j| ≤ c j := by
    simp only [scaled,Matrix.smul_apply,smul_eq_mul,Blocks.U,Matrix.of_apply]
    split
    · rw [abs_of_nonneg (by positivity)]
      have ht := one_div_le_one_div_of_le
        (Real.sqrt_pos_of_pos (half_pos (M.positive j))) (Real.sqrt_le_sqrt (hn j))
      simp only [Blocks.propn,Real.sqrt_div (Nat.cast_nonneg _),one_div,inv_div] at ht
      exact (div_eq_mul_inv _ _).symm.le.trans ht
    · simpa using hc j
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun j _ => hc j)
  rw [length_sq]
  refine (Finset.sum_le_sum fun j _ => sq_le_sq.mpr ((he j).trans (le_abs_self _))).trans ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hc j

/-- Expand a product into a sum of outer products, one per input row. -/
theorem product_rows {X : Rect n k} (hx : ∀ i, length X i ≤ L) (Y : Rect n l) :
    ‖Xᵀ * Y‖ ≤ L * ∑ i, length Y i := by
  let Z (i : Fin n) : Rect k l := Matrix.of fun a b => X i a * Y i b
  have he : Xᵀ * Y = ∑ i, Z i := by
    ext a b
    simp [Z,Matrix.mul_apply,Matrix.sum_apply]
  have hz (i) : ‖Z i‖ = length X i * length Y i := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (length_nn _ _) (length_nn _ _))).mp
    rw [rect_sq,mul_pow,length_sq,length_sq,Finset.sum_mul]
    simp only [Z,Matrix.of_apply,mul_pow,Finset.mul_sum]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (hz i).le.trans (mul_le_mul_of_nonneg_right (hx i) (length_nn Y i)))

theorem good_total (P : Sq n) : total (goodRows P) Finset.univ ≤ total P Finset.univ := by
  refine Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  simp only [goodRows,Envelope.erase,Matrix.of_apply]
  split <;> simp [sq_nonneg]

variable {B : Blocks n k} {P : Sq n}

theorem left_bound (hx : ∀ i, length (scaled B) i ≤ L) (hl : 0 ≤ L)
    (hk : total P Finset.univ ≤ K) : ‖(scaled B)ᵀ * P‖ ≤ L*K :=
  (product_rows hx P).trans (mul_le_mul_of_nonneg_left hk hl)

theorem project_eq (b : ℝ) (B : Blocks n k) (P : Sq n) :
    project b B P = (-1/b) • ((scaled B)ᵀ * P) := by
  rw [project,scaled,transpose_smul,Matrix.smul_mul,smul_smul]
  congr 1
  ring

theorem project_norm (hb : 0 < b) (hx : ∀ i, length (scaled B) i ≤ L) (hl : 0 ≤ L)
    (hk : total P Finset.univ ≤ K) :
    ‖project b B (goodRows P)‖ ≤ (1/b) * (L*K) := by
  rw [project_eq,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left (left_bound hx hl ((good_total P).trans hk)) (by positivity)

/-- The Gram identity gives a bound in the opposite order without using a
dimension-dependent Frobenius bound on the identity matrix. -/
theorem right_bound {G : Sq n} (hg : P + Pᵀ + P * Pᵀ = G)
    (hG : Real.sqrt n * ‖G‖ ≤ H) (hu : ‖B.U‖ = Real.sqrt k)
    (hx : ∀ i, length (scaled B) i ≤ L) (hl : 0 ≤ L)
    (hk : total P Finset.univ ≤ K) :
    ‖P * scaled B‖ ≤ H * Real.sqrt k + L*K + K*(L*K) := by
  let S := scaled B
  have ht : ‖Pᵀ * S‖ ≤ L*K := by
    rw [← frobenius_norm_transpose,transpose_mul,transpose_transpose]
    exact left_bound hx hl hk
  have h1 : ‖G * S‖ ≤ H * Real.sqrt k := by
    unfold S scaled
    rw [Matrix.mul_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc,hu]
    exact mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
  have h2 : ‖P * (Pᵀ * S)‖ ≤ K*(L*K) :=
    (frobenius_norm_mul _ _).trans
      (mul_le_mul ((norm_total P).trans hk) ht (norm_nonneg _) ((total_nn _ _).trans hk))
  have he : P * S = G * S - Pᵀ * S - P * (Pᵀ * S) := by
    rw [← hg,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc]
    abel
  change ‖P * S‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 ht)) h2)

end Diagonal.Envelope.Orientation
