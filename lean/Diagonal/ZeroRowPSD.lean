-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ZeroRowCLT
public import Diagonal.RotateSequence
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Transition.ZeroRow
open Envelope Crossing
variable {n : ℕ}

variable {M : Sq n} {δ ε : ℝ}

theorem entry_sq (h : M.PosSemidef) (i j : Fin n) :
    M i j ^ 2 ≤ M i i * M j j := by
  have hs : M j i = M i j :=
    congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h.isHermitian).eq i) j
  have he := (h.submatrix ![i,j]).det_nonneg
  rw [Matrix.det_fin_two] at he
  simp [hs] at he
  linarith only [he]

theorem row_sq_le (h : M.PosSemidef) (ht : M.trace ≤ 1) (i : Fin n) :
    energy (M i) ≤ M i i := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => entry_sq h i j
  rw [← Finset.mul_sum] at he
  exact he.trans (mul_le_of_le_one_right h.diag_nonneg ht)

theorem diag_cost (h : M.PosSemidef) : Correction.diagCost M = M.trace := by
  have hd (i) : 0 ≤ M i i := h.diag_nonneg
  simp only [Correction.diagCost,abs_of_nonneg (hd _),Matrix.trace,Matrix.diag_apply]

theorem root_sum (h : M.PosSemidef) (ht : M.trace ≤ 1) :
    (∑ i, Real.sqrt (M i i)) ≤ Real.sqrt n := by
  refine Real.le_sqrt_of_sq_le ?_
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => Real.sqrt (M i i))
  have hd (i) : 0 ≤ M i i := h.diag_nonneg
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Real.sq_sqrt (hd _)] at he
  exact he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ht)

theorem rows_le (h : M.PosSemidef) (ht : M.trace ≤ 1) :
    Correction.rows M ≤ Real.sqrt n :=
  (Correction.row_cost M).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    ((frob_le_trace h).trans ht))

theorem normalized_row (h : M.PosSemidef) (ht : M.trace ≤ 1)
    (hδ : 0 < δ) (hd : ∀ j, M j j ≤ δ^2) (i : Fin n) :
    ∃ v : V n, energy v ≤ 1 ∧ (∀ j, |v j| ≤ δ) ∧ M i = Real.sqrt (M i i) • v := by
  have hi : 0 ≤ M i i := h.diag_nonneg
  rcases hi.eq_or_lt with hz|hp
  · refine ⟨0,by simp [energy],fun j => by simpa using hδ.le,?_⟩
    ext j
    have h1 := entry_sq h i j
    rw [← hz,zero_mul] at h1
    simp only [Pi.smul_apply, Pi.zero_apply,smul_eq_mul,mul_zero]
    nlinarith
  let r := Real.sqrt (M i i)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr' : r^2 = M i i := Real.sq_sqrt hi
  refine ⟨fun j => M i j / r,?_,?_,?_⟩
  · simp only [energy,div_pow,← Finset.sum_div,hr']
    exact (div_le_one hp).mpr (row_sq_le h ht i)
  · intro j
    apply le_of_sq_le_sq _ hδ.le
    rw [sq_abs,div_pow,hr',div_le_iff₀' hp]
    exact (entry_sq h i j).trans (mul_le_mul_of_nonneg_left (hd j) hi)
  ext j
  exact (mul_div_cancel₀ _ hr.ne').symm

theorem absolute_smul (c : ℝ) (v : V n) :
    absoluteProjection (c • v) = |c| * absoluteProjection v := by
  simp only [absoluteProjection,smul_dotProduct,smul_eq_mul,abs_mul,mul_assoc,integral_const_mul]

theorem sqrt_energy_smul (c : ℝ) (v : V n) :
    Real.sqrt (energy (c • v)) = |c| * Real.sqrt (energy v) := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- Uniform projected first moments for all PSD matrices of small enough
diagonal, with a summed error at the square-root dimension scale. -/
theorem matrix_absolute (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} (D : Sq m), D.PosSemidef → D.trace ≤ 1 →
      (∀ j, D j j ≤ δ^2) →
      (∑ i, absoluteProjection (D i)) ≤
        Correction.rows D * (2 * Transition.bound 0) + Real.sqrt m * ε := by
  obtain ⟨r,hr,hu⟩ := uniform_absolute hε
  refine ⟨r,hr,?_⟩
  intro m D h ht hd
  have he (i : Fin m) : absoluteProjection (D i) ≤
      rowLen D i * (2 * Transition.bound 0) + Real.sqrt (D i i) * ε := by
    obtain ⟨v,hv,hv',hv''⟩ := normalized_row h ht hr hd i
    change absoluteProjection (D i) ≤ Real.sqrt (energy (D i)) * _ + _
    rw [congrArg absoluteProjection hv'', congrArg energy hv'', absolute_smul,
      sqrt_energy_smul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hu m v hv hv') (Real.sqrt_nonneg _)
  refine (Finset.sum_le_sum fun i _ => he i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (root_sum h ht) hε.le)

end Diagonal.Transition.ZeroRow

