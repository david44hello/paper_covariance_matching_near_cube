-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingRoot

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

/-- Covariance of the unwhitened body in the original cube coordinates. -/
def gramForm (P : Sq n) (r q : ℝ) : Prop :=
  ∀ i j : Fin n, ((1+P)*(1+P)ᵀ : Sq n) i j = (1+r)*(1:Sq n) i j - q

variable {P : Sq n} {r q : ℝ}

theorem diagonal_eq (h : gramForm P r q) (i : Fin n) :
    2 * P i i = r-q - rowLen P i ^ 2 := by
  have he := h i i
  rw [transpose_add,transpose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.one_apply_eq,transpose_apply,
    Matrix.mul_apply] at he
  simp only [transpose_apply, ← sq] at he
  rw [rowLen,Real.sq_sqrt (by positivity)]
  linarith

theorem diag_le (h : gramForm P r q) (I : Finset (Fin n)) :
    diagSum P I ≤ |(n:ℝ)*r| + |(n:ℝ)*q| + squares P I := by
  have he (i : Fin n) : |P i i| ≤ (|r|+|q|) + rowLen P i ^ 2 := by
    have hh := congrArg abs (diagonal_eq h i)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    have hl := abs_sub (r-q) (rowLen P i ^ 2)
    rw [abs_of_nonneg (sq_nonneg (rowLen P i))] at hl
    linarith [abs_sub r q,abs_nonneg (P i i)]
  refine (Finset.sum_le_sum fun i _ => he i).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun _ _ _ => add_nonneg (abs_nonneg r) (abs_nonneg q))).trans_eq ?_
  simp [abs_mul]

def rowVec (P : Sq n) (i : Fin n) : V n := P i
def sumRows (P : Sq n) : V n := ∑ i, rowVec P i

theorem sumRows_le (P : Sq n) : Linear.len (sumRows P) ≤ total P Finset.univ := by
  apply Linear.len_le_of_unit _ (total_nn _ _)
  intro u hu
  change |u ⬝ᵥ (∑ i, rowVec P i)| ≤ _
  rw [dotProduct_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Linear.dot_bound hu _).trans_eq (by simp [Linear.len,Linear.dot,rowLen,rowVec,sq])

theorem gram_rows (h : gramForm P r q) (i : Fin n) :
    (∑ j, P i j) + sumRows P i + rowVec P i ⬝ᵥ sumRows P = r - n*q := by
  have he (j : Fin n) : P i j + P j i + rowVec P i ⬝ᵥ rowVec P j = r * (1:Sq n) i j - q := by
    have hh := h i j
    rw [transpose_add,transpose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,transpose_apply,Matrix.mul_apply] at hh
    simp only [transpose_apply] at hh
    unfold dotProduct rowVec
    linarith
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.one_apply,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hh
  simp only [sumRows,Finset.sum_apply,dotProduct_sum]
  exact hh

theorem sum_projection (h : gramForm P r q) :
    2 * (∑ i, ∑ j, P i j) ≤ n * (r - n*q) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => gram_rows h i)
  have h1 : ∑ i, sumRows P i = ∑ i, ∑ j, P i j := by
    simp only [sumRows,Finset.sum_apply]
    unfold rowVec
    rw [Finset.sum_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,h1, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_dotProduct] at he
  have hn : 0 ≤ sumRows P ⬝ᵥ sumRows P := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  unfold sumRows at *
  linarith

def boundRow (K : ℝ) := 1 + K + K*K

theorem row_projection (h : gramForm P r q) {K : ℝ} (hk : total P Finset.univ ≤ K)
    (hr : |r - n*q| ≤ 1) (i : Fin n) : |∑ j, P i j| ≤ boundRow K := by
  have hn := (total_nn _ _).trans hk
  have hm := (sumRows_le P).trans hk
  have hl : rowLen P i ≤ K :=
    (Finset.single_le_sum (fun j _ => row_nn P j) (Finset.mem_univ i)).trans hk
  have hs : |sumRows P i| ≤ K := by
    exact (entry_le (Matrix.of (fun _ => sumRows P) : Sq n) i i).trans
      (by simpa [Linear.len,Linear.dot,rowLen,rowVec,sq] using hm)
  have hx : |rowVec P i ⬝ᵥ sumRows P| ≤ K*K := by
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j => |P i j|) (fun j => |sumRows P j|)
    simp only [sq_abs,← abs_mul] at hc
    rw [← energy_len] at hm
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hc.trans
      (mul_le_mul hl hm (Real.sqrt_nonneg _) hn))
  have he := gram_rows h i
  unfold boundRow
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hx,abs_le.mp hs,abs_le.mp hr]

def cutoff (n : ℕ) := (Real.sqrt (Real.sqrt n))⁻¹

theorem cutoff_sq (n : ℕ) : cutoff n ^ 2 = (Real.sqrt n)⁻¹ := by
  rw [cutoff,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem proj_loss (h : gramForm P r q) {K : ℝ} (hk : total P Finset.univ ≤ K)
    (hr : |r - n*q| ≤ 1) :
    Real.sqrt n * (n*q - r) / 2 ≤
    -diagProj (combined P (Envelope.small P)) +
      cutoff n * (boundRow K * K) + diagSum P (Envelope.small P) / Real.sqrt n := by
  let I := Envelope.small P
  let g := fun i => (∑ j, P i j) / Real.sqrt n
  have hn := (total_nn _ _).trans hk
  have hc : 0 ≤ cutoff n := by unfold cutoff; positivity
  have hb : 0 ≤ boundRow K := by unfold boundRow; positivity
  have hbad (i) (hi : i ∉ I) : -g i ≤ cutoff n * boundRow K * rowLen P i := by
    have h' : cutoff n ≤ rowLen P i := le_of_not_ge (by
      intro hl; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
    unfold g
    rw [div_eq_mul_inv,← cutoff_sq,← neg_mul]
    calc
      _ ≤ boundRow K * cutoff n ^ 2 := mul_le_mul_of_nonneg_right
        ((neg_le_abs _).trans (row_projection h hk hr i)) (sq_nonneg _)
      _ = cutoff n * boundRow K * cutoff n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (mul_nonneg hc hb)
  have hl : Real.sqrt n * (n*q - r) / 2 ≤ -(∑ i, g i) := by
    unfold g
    rw [← Finset.sum_div]
    by_cases hp : 0 < n
    · rw [← neg_div,le_div_iff₀ (by positivity : 0 < Real.sqrt n)]
      have hs := Real.sq_sqrt (Nat.cast_nonneg n)
      nlinarith only [sum_projection h,congrArg (· * ((n:ℝ)*q-r)) hs]
    simp [show n = 0 by omega]
  have ho : -(∑ i ∈ Iᶜ, g i) ≤ cutoff n * (boundRow K * K) := by
    rw [← Finset.sum_neg_distrib,← mul_assoc]
    refine (Finset.sum_le_sum fun i hi => hbad i (Finset.mem_compl.mp hi)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => row_nn P _).trans hk) (mul_nonneg hc hb)
  have he : diagProj (combined P I) =
      ∑ i ∈ I, g i - (∑ i ∈ I, P i i)/Real.sqrt n := by
    unfold diagProj combined g
    simp only [Finset.sum_apply,← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := split_diag P i (fun _ => 1)
    simp only [dotProduct,mul_one] at hh
    linarith
  have hh : -(∑ i ∈ I, P i i) / Real.sqrt n ≤ diagSum P I / Real.sqrt n :=
    div_le_div_of_nonneg_right ((neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _))
      (Real.sqrt_nonneg _)
  rw [neg_div] at hh
  rw [← Finset.sum_add_sum_compl I g] at hl
  change _ ≤ -diagProj (combined P I) + _ + diagSum P I / _
  linarith only [he,hl,ho,hh]

end Diagonal.Transition.Crossing
