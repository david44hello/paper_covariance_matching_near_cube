-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeCov
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Trace-zero logarithmic determinant estimate in §10. -/

theorem frob_trace {A : Mat n} (h : A.IsHermitian) :
    frob2 A = (A ^ 2).trace := by
  have hs := Matrix.isHermitian_iff_isSymm.mp h
  rw [pow_two, Matrix.trace, frob2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_two, hs.apply i j]

theorem trace_shift {A : Mat n} (h : A.IsHermitian) :
    ((A - 1) ^ 2).trace = ∑ i, (h.eigenvalues i - 1) ^ 2 := by
  let u := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have he : A = u (Matrix.diagonal h.eigenvalues) := by
    simpa [u, Function.comp_def] using h.spectral_theorem
  have he' : A - 1 = u (Matrix.diagonal (h.eigenvalues - 1)) := by
    have hd : Matrix.diagonal (h.eigenvalues - 1) = Matrix.diagonal h.eigenvalues - 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hd, map_sub, map_one, ← he]
  rw [he', ← map_pow, Matrix.diagonal_pow]
  unfold u
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp

theorem log_lower {x : ℝ} (hx : 1 / 2 ≤ x) :
    x - 1 - 2 * (x - 1) ^ 2 ≤ Real.log x := by
  have hp : 0 < x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hs := mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ 2*x-1 by linarith)
  apply le_of_mul_le_mul_left _ hp
  have ht := mul_le_mul_of_nonneg_left hl hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at ht
  linarith

theorem logdet_lower {A : Mat n} (ha : A.IsHermitian) (ht : A.trace = n)
    (hs : frob2 (A - 1) ≤ 1 / 4) :
    -(2 * frob2 (A - 1)) ≤ Real.log A.det := by
  have he : frob2 (A - 1) = ∑ i, (ha.eigenvalues i - 1) ^ 2 := by
    rw [frob_trace (ha.sub (Matrix.isHermitian_one)), trace_shift ha]
  have hmin (i : Fin n) : 1 / 2 ≤ ha.eigenvalues i := by
    have hb := Finset.single_le_sum (f := fun j => (ha.eigenvalues j - 1) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← he] at hb
    nlinarith only [hb, hs]
  have htr : (∑ i, ha.eigenvalues i) = n := by
    simpa using ha.trace_eq_sum_eigenvalues.symm.trans ht
  have hd : A.det = ∏ i, ha.eigenvalues i := by simpa using ha.det_eq_prod_eigenvalues
  rw [hd, Real.log_prod (fun i _ => ne_of_gt (show 0 < ha.eigenvalues i by linarith [hmin i]))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => log_lower (hmin i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htr, ← Finset.mul_sum, ← he] at h
  simpa using h

def entropy (f : Density n) := -(∫ x, f x * Real.log (f x))

theorem gap_upper (hf : IsLaw f) (hv : UnitVar f)
    (hs : covError f ^ 2 ≤ 1 / 4) {r : ℝ}
    (he : entropy f ≤ n * Real.log 2 + r) :
    G f ≤ 2 * r + 2 * covError f ^ 2 := by
  have hpos : ((3 : ℝ) • cov f).PosDef :=
    hf.cov_posDef.smul (by norm_num : (0 : ℝ) < 3)
  have htr : ((3 : ℝ) • cov f).trace = n := by
    simp [Matrix.trace, show ∀ i, cov f i i = 1/3 from hv]
  rw [cov_sq] at hs ⊢
  have h := logdet_lower hpos.isHermitian htr hs
  rw [Matrix.det_smul, Fintype.card_fin, Real.log_mul (by positivity) hf.cov_posDef.det_pos.ne',
    Real.log_pow] at h
  have hl : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  change 2 * entropy f - n * Real.log 12 - Real.log (cov f).det ≤ _
  rw [hl]
  unfold err
  linarith

end Escape
end Diagonal
