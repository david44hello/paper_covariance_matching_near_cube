-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Match (rows)
open LogConcaveEntropy278.Affine (mat_apply)

/-- The lower estimate of LocalTV Lemma 9.2. Reorienting columns leaves
the reference law unchanged. -/
def LocalRows (C : ℝ) : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ B : Frame m, ∃ P : Frame m, reference P = reference B ∧
    min 1 (rows (mat P - 1)) ≤ C * tv (cube m) (reference B)

theorem row_dot (D : Sq n) (x : V n) (hx : x ∈ Q n) (i : Fin n) :
    |∑ j, D i j * x j| ≤ Match.row D i * Real.sqrt n := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D i) x).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_sum fun j _ => by
      nlinarith [hx j, sq_abs (x j), abs_nonneg (x j)]
    _ = _ := by simp

theorem move (hn : 0 < n) (P : Frame n) (x : V n) (hx : x ∈ Q n) :
    |diagProj (P x) - diagProj x| ≤ rows (mat P - 1) := by
  have hr : 0 < Real.sqrt n := by positivity
  rw [diagProj, diagProj, ← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr,
    ← Finset.sum_sub_distrib, rows, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have he : ∑ j, (mat P-1) i j * x j = P x i - x i := by
    rw [mat_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact he ▸ row_dot (mat P - 1) x hx i

theorem rows_defect (hn : 0 < n) (P : Frame n) :
    Real.sqrt n * defect (mat P * (mat P)ᵀ) ≤ 2 * rows (mat P - 1) := by
  let D := mat P
  have he : (∑ i, ∑ j, (1 - D * Dᵀ) i j) =
      ∑ k, (1 - (∑ i, D i k)^2) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    simp_rw [show ∀ i, (∑ j, ∑ k, D i k * D j k) = ∑ k, ∑ j, D i k * D j k from fun i => Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sq]
  have h1 : (∑ k, (1 - (∑ i, D i k)^2)) ≤ 2 * (∑ i, ∑ k, -(D - 1) i k) := by
    rw [Finset.sum_comm (f := fun i k => -(D-1) i k), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Matrix.sub_apply, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    nlinarith [sq_nonneg ((∑ i, D i k) - 1)]
  have h2 : (∑ i, ∑ k, -(D - 1) i k) ≤ rows (D-1) * Real.sqrt n := by
    rw [rows, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_neg_distrib]
    apply (neg_le_abs _).trans
    simpa only [mul_one] using row_dot (D-1) (fun _ => 1) (fun _ => by norm_num) i
  have hn' : 0 < Real.sqrt n := by positivity
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc, Real.mul_self_sqrt (by positivity), defect, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  change (∑ i, ∑ j, (1 - D*Dᵀ) i j) ≤ Real.sqrt n * (2*rows (D-1))
  rw [he]
  linarith only [h1,h2]

theorem defect_le (hn : 0 < n) (g : Density n) :
    defect ((3:ℝ) • cov g) ≤ covError g := by
  let D := (3:ℝ) • cov g - 1
  have h : (∑ i, ∑ j, D i j)^2 ≤ (n:ℝ)^2 * (∑ i, ∑ j, D i j ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
      (fun i => ∑ j, D i j)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    apply h1.trans
    rw [sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1:ℝ)) (D i)
  rw [defect, div_le_iff₀ (by positivity : 0 < (n:ℝ)), ← neg_sub ((3:ℝ) • cov g) 1]
  simp only [Matrix.neg_apply, Finset.sum_neg_distrib]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  rw [neg_sq, mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact h

theorem triangle {s p : ℝ} (hs : 0 < s) (hp : tail n s = p) (B : Frame n) :
    tv (cube n) (reference B) ≤ p + tv (raw n s) (reference B) := by
  have hh : tv (cube n) (raw n s) = tv (raw n s) (cube n) := by
    simp only [tv, abs_sub_comm (cube n _)]
  rw [← tv_eq hs hp, ← hh]
  exact Match.tv_triangle (cube_isLaw n) (caps_body n hs).1.isLaw (reference_isLaw B)

theorem pull_match {g : Density n} (hg : IsLaw g) (A B : Frame n)
    (hm : Matched (transform A 0 g) B) : Matched g (B.trans A.symm) :=
  Match.map_matched A.symm B hg hm

theorem gram_eq {P B : Frame n} {g : Density n} (hm : Matched g B)
    (he : reference P = reference B) :
    mat P * (mat P)ᵀ = (3:ℝ) • cov g := by
  rw [← reference_cov, he, show cov (reference B) = cov g from hm]

end Diagonal.Transition.CapOrder
