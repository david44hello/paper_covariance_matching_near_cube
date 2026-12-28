-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.PriceSums

/-! The finite-sum calculation in the proof of Corollary `cor:price`.
The parameter `μ` is arbitrary, with `μ = 2 / 15` in the paper.
The pair-sum lower bound is an explicit hypothesis. -/

variable {n : ℕ}

def D (w'' : V n) : ℝ := ∑ i, w'' i

def pairTerm (w w' w'' : V n) (i j : Fin n) : ℝ :=
  w'' i * w j + w i * w'' j - 2 * w' i * w' j

def pairSum (w w' w'' : V n) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, pairTerm w w' w'' i j) / 2

def diagonalError (w w' w'' : V n) : ℝ :=
  ∑ i, (w' i ^ 2 - w'' i * w i)

theorem D_eq (x : V n) {w'' : V n}
    (h : ∀ i, w'' i = 3 * x i ^ 2 - 1) :
    D w'' = 3 * (∑ i, x i ^ 2) - (n : ℝ) := by
  simp only [D, h, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem pairTerm_symm (w w' w'' : V n) (i j : Fin n) :
    pairTerm w w' w'' i j = pairTerm w w' w'' j i := by
  unfold pairTerm
  ring

/-- Each unordered pair occurs twice in the ordered sum. -/
theorem pairSum_eq_sum_lt (w w' w'' : V n) :
    pairSum w w' w'' =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        pairTerm w w' w'' i j := by
  let t (i j : Fin n) : ℝ :=
    if i < j then pairTerm w w' w'' i j else 0
  have hrow (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, pairTerm w w' w'' i j) =
        ∑ j, (t i j + t j i) := by
    rw [← Finset.sum_erase_add _ (fun j => t i j + t j i)
      (Finset.mem_univ i)]
    have hz : t i i = 0 := by simp [t]
    simp only [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [t, h, not_lt_of_ge h.le]
    · exact ((Finset.mem_erase.mp hj).1 h.symm).elim
    · simpa [t, h, not_lt_of_ge h.le] using
        pairTerm_symm w w' w'' i j
  have hswap : (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j :=
    Finset.sum_comm
  simp only [pairSum, hrow, Finset.sum_add_distrib, Finset.sum_filter]
  change ((∑ i, ∑ j, t i j) + (∑ i, ∑ j, t j i)) / 2 =
    ∑ i, ∑ j, t i j
  rw [hswap]
  ring

/-- Exact expansion, including the correction for excluded diagonal pairs. -/
theorem pairSum_eq (μ : ℝ) (w w' w'' : V n) :
    pairSum w w' w'' =
      (n : ℝ) * μ * D w'' +
        D w'' * (∑ i, (w i - μ)) -
        (∑ i, w' i) ^ 2 + diagonalError w w' w'' := by
  have hall :
      (∑ i, ∑ j, pairTerm w w' w'' i j) =
        2 * (D w'' * (∑ i, w i) - (∑ i, w' i) ^ 2) := by
    simp only [pairTerm, D, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hrow (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, pairTerm w w' w'' i j) =
        (∑ j, pairTerm w w' w'' i j) - pairTerm w w' w'' i i :=
    eq_sub_of_add_eq (Finset.sum_erase_add _
      (pairTerm w w' w'' i) (Finset.mem_univ i))
  have hdiag (i : Fin n) :
      pairTerm w w' w'' i i =
        -2 * (w' i ^ 2 - w'' i * w i) := by
    unfold pairTerm
    ring
  simp only [pairSum, hrow, Finset.sum_sub_distrib]
  rw [hall]
  simp only [hdiag, diagonalError, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The expansion in upper-triangular form with both error terms visible. -/
theorem sum_lt_eq (μ : ℝ) (w w' w'' : V n) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (w'' i * w j + w i * w'' j - 2 * w' i * w' j)) =
      (n : ℝ) * μ * D w'' +
        D w'' * (∑ i, (w i - μ)) -
        (∑ i, w' i) ^ 2 +
        (∑ i, w' i ^ 2) - ∑ i, w'' i * w i := by
  change (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    pairTerm w w' w'' i j) = _
  rw [← pairSum_eq_sum_lt, pairSum_eq μ, diagonalError,
    Finset.sum_sub_distrib (f := fun i => w' i ^ 2)
      (g := fun i => w'' i * w i)]
  ring

private theorem abs_sum_le_const {v : V n} {K : ℝ}
    (hv : ∀ i, |v i| ≤ K) :
    |∑ i, v i| ≤ K * (n : ℝ) := by
  calc
    |∑ i, v i| ≤ ∑ i, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun i _ => hv i
    _ = K * (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]

/-- The single-index correction has absolute value at most `3n`. -/
theorem abs_diagonalError_le {w w' w'' : V n}
    (hw : ∀ i, |w i| ≤ 1)
    (hw' : ∀ i, |w' i| ≤ 1)
    (hw'' : ∀ i, |w'' i| ≤ 2) :
    |diagonalError w w' w''| ≤ 3 * (n : ℝ) := by
  unfold diagonalError
  refine abs_sum_le_const fun i => ?_
  refine (abs_sub _ _).trans ?_
  rw [pow_two, abs_mul, abs_mul]
  have h₁ := mul_le_mul (hw' i) (hw' i) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (hw'' i) (hw i) (abs_nonneg _) (by norm_num)
  linarith only [h₁, h₂]

/-- A lower bound of `-B` on the pair sum gives an unnormalized
lower bound on `n * μ * D`, including when `n = 0`. -/
theorem D_lower_bound (μ : ℝ) {B : ℝ} {w w' w'' : V n}
    (hw : ∀ i, |w i| ≤ 1)
    (hw' : ∀ i, |w' i| ≤ 1)
    (hw'' : ∀ i, |w'' i| ≤ 2)
    (hpair : -B ≤ pairSum w w' w'') :
    (∑ i, w' i) ^ 2 - D w'' * (∑ i, (w i - μ)) -
      (B + 3 * (n : ℝ)) ≤ (n : ℝ) * μ * D w'' := by
  rw [pairSum_eq μ] at hpair
  have he := (abs_le.mp (abs_diagonalError_le hw hw' hw'')).2
  linarith only [hpair, he]

private theorem normalize_bound {q r d μ C : ℝ} (hn : 0 < n)
    (h : q - r - (C * (n : ℝ) + 3 * (n : ℝ)) ≤
      (n : ℝ) * μ * d) :
    q / (n : ℝ) - r / (n : ℝ) - (C + 3) ≤ μ * d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, sub_le_iff_le_add, div_le_iff₀ hn']
  linear_combination h

private theorem normalized_product (n : ℕ) (a b : ℝ) :
    a / Real.sqrt n * (b / Real.sqrt n) = a * b / (n : ℝ) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- The normalized pointwise estimate with explicit loss `C + 3`. -/
theorem D_lower_bound_normalized (μ : ℝ) {C : ℝ}
    {w w' w'' : V n} (hn : 0 < n)
    (hw : ∀ i, |w i| ≤ 1)
    (hw' : ∀ i, |w' i| ≤ 1)
    (hw'' : ∀ i, |w'' i| ≤ 2)
    (hpair : -(C * (n : ℝ)) ≤ pairSum w w' w'') :
    ((∑ i, w' i) / Real.sqrt n) ^ 2 -
      D w'' / Real.sqrt n * ((∑ i, (w i - μ)) / Real.sqrt n) -
      (C + 3) ≤ μ * D w'' := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), normalized_product]
  exact normalize_bound hn (D_lower_bound μ hw hw' hw'' hpair)

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {w w' w'' : Ω → V n}

/-- Exchange the pair sum with integration under any measure for
which the individual upper-triangular terms are integrable. -/
theorem integral_pairSum_eq_sum_lt
    (hij : ∀ i j : Fin n, i < j →
      Integrable (fun x => pairTerm (w x) (w' x) (w'' x) i j) P) :
    (∫ x, pairSum (w x) (w' x) (w'' x) ∂P) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∫ x, pairTerm (w x) (w' x) (w'' x) i j ∂P := by
  have hi (i j : Fin n)
      (hj : j ∈ Finset.univ.filter (fun k => i < k)) :
      Integrable (fun x => pairTerm (w x) (w' x) (w'' x) i j) P :=
    hij i j (Finset.mem_filter.mp hj).2
  have hr (i : Fin n) :
      Integrable (fun x =>
        ∑ j ∈ Finset.univ.filter (fun j => i < j),
          pairTerm (w x) (w' x) (w'' x) i j) P :=
    integrable_finsetSum _ (hi i)
  simp_rw [pairSum_eq_sum_lt]
  rw [integral_finsetSum _ (fun i _ => hr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]

/-- Exact integrated expansion under an arbitrary measure. -/
theorem integral_pairSum_eq (μ : ℝ)
    (hd : Integrable (fun x => D (w'' x)) P)
    (hr : Integrable
      (fun x => D (w'' x) * (∑ i, (w x i - μ))) P)
    (hq : Integrable (fun x => (∑ i, w' x i) ^ 2) P)
    (he : Integrable
      (fun x => diagonalError (w x) (w' x) (w'' x)) P) :
    (∫ x, pairSum (w x) (w' x) (w'' x) ∂P) =
      (n : ℝ) * μ * (∫ x, D (w'' x) ∂P) +
        (∫ x, D (w'' x) * (∑ i, (w x i - μ)) ∂P) -
        (∫ x, (∑ i, w' x i) ^ 2 ∂P) +
        (∫ x, diagonalError (w x) (w' x) (w'' x) ∂P) := by
  have ha : Integrable (fun x =>
      (n : ℝ) * μ * D (w'' x) +
        D (w'' x) * (∑ i, (w x i - μ))) P :=
    (hd.const_mul ((n : ℝ) * μ)).add hr
  simp_rw [pairSum_eq μ]
  rw [integral_add (ha.sub' hq) he, integral_sub ha hq,
    integral_add (hd.const_mul ((n : ℝ) * μ)) hr, integral_const_mul]

private theorem coord_integrable [IsFiniteMeasure P]
    {v : Ω → V n} {K : ℝ}
    (hm : ∀ i, AEStronglyMeasurable (fun x => v x i) P)
    (hb : ∀ᵐ x ∂P, ∀ i, |v x i| ≤ K) (i : Fin n) :
    Integrable (fun x => v x i) P := by
  refine (integrable_const (μ := P) K).mono' (hm i) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs]
  exact hx i

private theorem mul_integrable_of_bound {f g : Ω → ℝ} {K : ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (hb : ∀ᵐ x ∂P, |f x| ≤ K) :
    Integrable (fun x => f x * g x) P := by
  refine (hg.abs.const_mul K).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  change ‖f x * g x‖ ≤ K * |g x|
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The expected-value inequality in §15. Only the expected pair sum
needs a lower bound. The coordinate bounds hold almost everywhere,
and no independence assumption is required. -/
theorem expected_D_lower_bound [IsProbabilityMeasure P]
    (μ : ℝ) {C : ℝ} (hn : 0 < n)
    (mw : ∀ i, AEStronglyMeasurable (fun x => w x i) P)
    (mw' : ∀ i, AEStronglyMeasurable (fun x => w' x i) P)
    (mw'' : ∀ i, AEStronglyMeasurable (fun x => w'' x i) P)
    (hw : ∀ᵐ x ∂P, ∀ i, |w x i| ≤ 1)
    (hw' : ∀ᵐ x ∂P, ∀ i, |w' x i| ≤ 1)
    (hw'' : ∀ᵐ x ∂P, ∀ i, |w'' x i| ≤ 2)
    (hpair : -(C * (n : ℝ)) ≤
      ∫ x, pairSum (w x) (w' x) (w'' x) ∂P) :
    (∫ x, ((∑ i, w' x i) / Real.sqrt n) ^ 2 ∂P) -
      (∫ x, D (w'' x) / Real.sqrt n *
        ((∑ i, (w x i - μ)) / Real.sqrt n) ∂P) -
      (C + 3) ≤ μ * (∫ x, D (w'' x) ∂P) := by
  have iw := coord_integrable mw hw
  have iw' := coord_integrable mw' hw'
  have iw'' := coord_integrable mw'' hw''
  have hd : Integrable (fun x => D (w'' x)) P := by
    unfold D
    exact integrable_finsetSum _ fun i _ => iw'' i
  have hs : Integrable (fun x => ∑ i, (w x i - μ)) P :=
    integrable_finsetSum _ fun i _ =>
      (iw i).sub' (integrable_const μ)
  have hp : Integrable (fun x => ∑ i, w' x i) P :=
    integrable_finsetSum _ fun i _ => iw' i
  have hr : Integrable
      (fun x => D (w'' x) * (∑ i, (w x i - μ))) P := by
    refine mul_integrable_of_bound (K := 2 * (n : ℝ)) hd hs ?_
    filter_upwards [hw''] with x hx
    exact abs_sum_le_const hx
  have hq : Integrable (fun x => (∑ i, w' x i) ^ 2) P := by
    simp only [pow_two]
    refine mul_integrable_of_bound (K := 1 * (n : ℝ)) hp hp ?_
    filter_upwards [hw'] with x hx
    exact abs_sum_le_const hx
  have he : Integrable
      (fun x => diagonalError (w x) (w' x) (w'' x)) P := by
    simp only [diagonalError, pow_two]
    refine integrable_finsetSum _ fun i _ => ?_
    exact (mul_integrable_of_bound (K := 1) (iw' i) (iw' i)
      (hw'.mono fun x hx => hx i)).sub'
        (mul_integrable_of_bound (K := 2) (iw'' i) (iw i)
          (hw''.mono fun x hx => hx i))
  have herror :
      (∫ x, diagonalError (w x) (w' x) (w'' x) ∂P) ≤
        3 * (n : ℝ) := by
    have hle : ∀ᵐ x ∂P,
        diagonalError (w x) (w' x) (w'' x) ≤ 3 * (n : ℝ) := by
      filter_upwards [hw, hw', hw''] with x hx hx' hx''
      exact (abs_le.mp (abs_diagonalError_le hx hx' hx'')).2
    simpa using integral_mono_ae he
      (integrable_const (3 * (n : ℝ))) hle
  rw [integral_pairSum_eq μ hd hr hq he] at hpair
  simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    normalized_product, integral_div]
  apply normalize_bound hn
  linarith only [hpair, herror]

end Expectation

end Diagonal.PriceSums
