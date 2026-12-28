-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.RankOne

variable {n k : ℕ}

/-! Finite-dimensional comparisons for the rigidity argument in §15.
Euclidean lengths and Frobenius norms are expressed through finite sums. -/

/-- The signed diagonal associated to `v`, choosing the positive sign at zero. -/
def signedDiagonal (v : V n) : V n :=
  fun i => (if 0 ≤ v i then (1 : ℝ) else -1) / Real.sqrt n

theorem signedDiagonal_sq (v : V n) (i : Fin n) :
    signedDiagonal v i ^ 2 = 1 / (n : ℝ) := by
  rw [signedDiagonal, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  split <;> norm_num

theorem signedDiagonal_unit (v : V n) (hn : n ≠ 0) :
    ∑ i, signedDiagonal v i ^ 2 = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [signedDiagonal_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_one, div_self hn']

theorem signedDiagonal_dot (v : V n) :
    (∑ i, v i * signedDiagonal v i) = (∑ i, |v i|) / Real.sqrt n := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signedDiagonal, ← mul_div_assoc]
  by_cases hi : 0 ≤ v i
  · rw [ite_eq_left hi, mul_one, abs_of_nonneg hi]
  · rw [ite_eq_right hi, mul_neg_one, abs_of_neg (lt_of_not_ge hi)]

/-- The deficit in the normalized ℓ¹ norm determines the squared distance
to the signed diagonal. -/
theorem signedDiagonal_dist_sq {v : V n} (hv : ∑ i, v i ^ 2 = 1) :
    (∑ i, (v i - signedDiagonal v i) ^ 2) =
      2 - 2 * (∑ i, |v i|) / Real.sqrt n := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    simp at hv
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hv, signedDiagonal_unit v hn, signedDiagonal_dot]
  ring

/-- The squared Frobenius distance to a unit rank-one projection.
No symmetry assumption on `W` is needed. -/
theorem frobenius_sub_rankOne_sq (W : Matrix (Fin n) (Fin n) ℝ)
    {u : V n} (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, ∑ j, (W i j - u i * u j) ^ 2) =
      (∑ i, ∑ j, W i j ^ 2) -
        2 * (∑ i, ∑ j, u i * W i j * u j) + 1 := by
  have he (i j : Fin n) :
      (W i j - u i * u j) ^ 2 =
        W i j ^ 2 - 2 * (u i * W i j * u j) + u i ^ 2 * u j ^ 2 := by
    ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hu, mul_one]

/-- The squared eigenvalue sum is bounded by the largest eigenvalue
when the nonnegative eigenvalues have total mass at most one. -/
theorem sum_sq_le_top {w : V k} (a : Fin k)
    (hw : ∀ j, 0 ≤ w j) (hmax : ∀ j, w j ≤ w a)
    (htotal : ∑ j, w j ≤ 1) :
    ∑ j, w j ^ 2 ≤ w a := by
  calc
    ∑ j, w j ^ 2 ≤ ∑ j, w a * w j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hmax j) (hw j)
    _ ≤ w a := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hw a) htotal

theorem tail_sq_le {w : V k} (a : Fin k)
    (hw : ∀ j, 0 ≤ w j) (hmax : ∀ j, w j ≤ w a)
    (htotal : ∑ j, w j ≤ 1) :
    ∑ j ∈ Finset.univ.erase a, w j ^ 2 ≤ w a - w a ^ 2 := by
  have h := sum_sq_le_top a hw hmax htotal
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at h
  exact le_sub_iff_add_le.mpr h

/-- The normalized Gaussian first absolute moment, expressed through
the row standard deviations of the retained spectral terms. -/
def rowMean (w : V k) (v : Fin k → V n) (s : Finset (Fin k)) : ℝ :=
  (∑ i, Real.sqrt (∑ j ∈ s, (w j * v j i) ^ 2)) / Real.sqrt n

/-- Cauchy–Schwarz over rows, valid for every subset of the spectrum. -/
theorem rowMean_sq_le (w : V k) {v : Fin k → V n}
    (hv : ∀ j, ∑ i, v j i ^ 2 = 1) (s : Finset (Fin k)) :
    rowMean w v s ^ 2 ≤ ∑ j ∈ s, w j ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp [rowMean]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (∑ j ∈ s, (w j * v j i) ^ 2))
  have he (i : Fin n) :
      Real.sqrt (∑ j ∈ s, (w j * v j i) ^ 2) ^ 2 =
        ∑ j ∈ s, (w j * v j i) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs :
      (∑ i, ∑ j ∈ s, (w j * v j i) ^ 2) = ∑ j ∈ s, w j ^ 2 := by
    rw [Finset.sum_comm]
    simp only [mul_pow, ← Finset.mul_sum, hv, mul_one]
  simp only [he, hs, Finset.card_univ, Fintype.card_fin] at hc
  rw [rowMean, div_pow, Real.sq_sqrt hn'.le, div_le_iff₀ hn',
    mul_comm (∑ j ∈ s, w j ^ 2)]
  exact hc

theorem rowMean_sq_le_top {w : V k} {v : Fin k → V n}
    (hv : ∀ j, ∑ i, v j i ^ 2 = 1) (a : Fin k)
    (hw : ∀ j, 0 ≤ w j) (hmax : ∀ j, w j ≤ w a)
    (htotal : ∑ j, w j ≤ 1) :
    rowMean w v Finset.univ ^ 2 ≤ w a :=
  (rowMean_sq_le w hv Finset.univ).trans (sum_sq_le_top a hw hmax htotal)

/-- Separate the leading eigenvector from the remaining row variances. -/
theorem rowMean_le_top_add_tail (w : V k) (v : Fin k → V n)
    (a : Fin k) (ha : 0 ≤ w a) :
    rowMean w v Finset.univ ≤
      w a * ((∑ i, |v a i|) / Real.sqrt n) +
        rowMean w v (Finset.univ.erase a) := by
  unfold rowMean
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity)]
  simp only [mul_pow, sq_abs]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

/-- Quantitative passage from the Gaussian mean deficit to the signed
diagonal direction of the leading eigenvector. -/
theorem signedDiagonal_dist_sq_le {w : V k} {v : Fin k → V n}
    (hv : ∀ j, ∑ i, v j i ^ 2 = 1) (a : Fin k)
    (hw : ∀ j, 0 ≤ w j) (hmax : ∀ j, w j ≤ w a)
    (htotal : ∑ j, w j ≤ 1) :
    (∑ i, (v a i - signedDiagonal (v a) i) ^ 2) ≤
      2 * (1 - rowMean w v Finset.univ + Real.sqrt (w a - w a ^ 2)) := by
  have hwa : w a ≤ 1 :=
    (Finset.single_le_sum (f := w) (fun j _ => hw j)
      (Finset.mem_univ a)).trans htotal
  have ht : rowMean w v (Finset.univ.erase a) ^ 2 ≤ w a - w a ^ 2 :=
    (rowMean_sq_le w hv _).trans (tail_sq_le a hw hmax htotal)
  have hr : rowMean w v (Finset.univ.erase a) ≤ Real.sqrt (w a - w a ^ 2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ((sq_nonneg _).trans ht)]
    exact ht
  have hfirst := mul_le_of_le_one_left
    (show 0 ≤ (∑ i, |v a i|) / Real.sqrt n by positivity) hwa
  have hm := rowMean_le_top_add_tail w v a (hw a)
  rw [signedDiagonal_dist_sq (hv a), mul_div_assoc]
  linarith only [hm, hfirst, hr]

/-- Frobenius Cauchy–Schwarz for a bilinear form. -/
theorem bilinear_le (W : Matrix (Fin n) (Fin n) ℝ) (x y : V n) :
    |∑ i, ∑ j, x i * W i j * y j| ≤
      Real.sqrt (∑ i, ∑ j, W i j ^ 2) *
        Real.sqrt ((∑ i, x i ^ 2) * ∑ j, y j ^ 2) := by
  have hs : (∑ i, ∑ j, (x i * y j) ^ 2) =
      (∑ i, x i ^ 2) * ∑ j, y j ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Fin n × Fin n => |W p.1 p.2|)
    (fun p => |x p.1 * y p.2|)
  simp only [Fintype.sum_prod_type, sq_abs, hs] at hc
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hc)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show x i * W i j * y j = W i j * (x i * y j) by ring, abs_mul]

/-- Transfer a quadratic form estimate between two Euclidean unit vectors. -/
theorem quadratic_sub_le (W : Matrix (Fin n) (Fin n) ℝ)
    {v u : V n} (hv : ∑ i, v i ^ 2 = 1) (hu : ∑ i, u i ^ 2 = 1) :
    |(∑ i, ∑ j, v i * W i j * v j) - (∑ i, ∑ j, u i * W i j * u j)| ≤
      2 * (Real.sqrt (∑ i, ∑ j, W i j ^ 2) *
        Real.sqrt (∑ i, (v i - u i) ^ 2)) := by
  have h₁ := bilinear_le W (fun i => v i - u i) v
  have h₂ := bilinear_le W u (fun i => v i - u i)
  rw [hv, mul_one] at h₁
  rw [hu, one_mul] at h₂
  have he (i j : Fin n) :
      (v i - u i) * W i j * v j + u i * W i j * (v j - u j) =
        v i * W i j * v j - u i * W i j * u j := by
    ring
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  simpa only [← Finset.sum_add_distrib, he, Finset.sum_sub_distrib, two_mul] using h

/-- The Rayleigh quotient of a unit eigenvector is its eigenvalue. -/
theorem quadratic_eq_eigenvalue (W : Matrix (Fin n) (Fin n) ℝ)
    {v : V n} {μ : ℝ} (hv : ∑ i, v i ^ 2 = 1)
    (heig : ∀ i, ∑ j, W i j * v j = μ * v i) :
    (∑ i, ∑ j, v i * W i j * v j) = μ := by
  calc
    (∑ i, ∑ j, v i * W i j * v j) = ∑ i, μ * v i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, heig]
      ring
    _ = μ := by rw [← Finset.mul_sum, hv, mul_one]

/-- Transfer the leading eigenvalue to the signed diagonal direction. -/
theorem signedDiagonal_quadratic_le (W : Matrix (Fin n) (Fin n) ℝ)
    {v : V n} {μ : ℝ} (hv : ∑ i, v i ^ 2 = 1)
    (heig : ∀ i, ∑ j, W i j * v j = μ * v i) :
    |μ - (∑ i, ∑ j, signedDiagonal v i * W i j * signedDiagonal v j)| ≤
      2 * (Real.sqrt (∑ i, ∑ j, W i j ^ 2) *
        Real.sqrt (2 - 2 * (∑ i, |v i|) / Real.sqrt n)) := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    simp at hv
  have h := quadratic_sub_le W hv (signedDiagonal_unit v hn)
  rw [quadratic_eq_eigenvalue W hv heig, signedDiagonal_dist_sq hv] at h
  exact h

end Diagonal.RankOne
