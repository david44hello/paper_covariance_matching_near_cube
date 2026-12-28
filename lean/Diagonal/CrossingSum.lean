-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingError

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

section Sums
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem slot (w : Fin k → α → ℝ) (f : α → ℝ) (i : Fin k) :
    ∑ a : Fin k → α, (∏ l, w l (a l)) * f (a i) =
      (∑ x, w i x * f x) * ∏ l ∈ Finset.univ.erase i, ∑ x, w l x := by
  let g := fun l x => w l x * (if l = i then f x else 1)
  have he (a : Fin k → α) : ∏ l, g l (a l) = (∏ l, w l (a l)) * f (a i) := by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [← he]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [g]
  refine Finset.prod_congr rfl fun l hl => ?_
  simp [g, (Finset.mem_erase.mp hl).1]

theorem slot₂ (w : α → ℝ) (f : α → α → ℝ) (i j : Fin k) (h : i ≠ j) :
    ∑ a : Fin k → α, (∏ l, w (a l)) * f (a i) (a j) =
      (∑ x, ∑ y, w x * w y * f x y) * (∑ x, w x) ^ (k-2) := by
  let g := fun x (l : Fin k) y => w y * (if l = i then flag (y = x) else 1)
  have he (a : Fin k → α) : (∏ l, w (a l)) * f (a i) (a j) =
      ∑ x, (∏ l, g x l (a l)) * f x (a j) := by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp [flag, mul_ite, ite_mul]
  simp_rw [he]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slot (g x) (f x) j, ← Finset.mul_prod_erase _ _
    (show i ∈ Finset.univ.erase j by simp [h])]
  have he' : (∏ l ∈ (Finset.univ.erase j).erase i, ∑ y, g x l y) =
      (∑ y, w y) ^ (k-2) := by
    refine (Finset.prod_congr rfl (g := fun _ => ∑ y, w y) ?_).trans ?_
    · intro l hl
      simp [g,(Finset.mem_erase.mp hl).1]
    rw [Finset.prod_const, Finset.card_erase_of_mem (by simp [h]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin]
    rfl
  rw [he']
  simp only [g, Ne.symm h, ↓reduceIte, mul_one, flag, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  simp only [← mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end Sums

variable (P : Sq n) (I : Finset (Fin n))

def total := ∑ i ∈ I, rowLen P i
def squares := ∑ i ∈ I, rowLen P i ^ 2
def diagSum := ∑ i ∈ I, |P i i|

theorem total_nn : 0 ≤ total P I := Finset.sum_nonneg fun _ _ => row_nn _ _
theorem squares_nn : 0 ≤ squares P I := by unfold squares; positivity
theorem diagSum_nn : 0 ≤ diagSum P I := by unfold diagSum; positivity

theorem fee_bound :
    (∑ i : I, rowLen P i * fee P i) ≤ diagSum P I + squares P I := by
  rw [diagSum,squares,← Finset.sum_add_distrib, ← Finset.sum_attach I]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [fee,mul_add,← sq]
  rcases (row_nn P i).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact add_le_add (abs_nonneg _) le_rfl
  rw [mul_div_cancel₀ _ h.ne']

theorem pair_bound :
    (∑ i : I, ∑ j : I, rowLen P i * rowLen P j * pair P i j) ≤
      total P I * (2 * Real.sqrt (squares P I)) + squares P I := by
  rw [total, Finset.sum_mul, squares, ← Finset.sum_add_distrib, ← Finset.sum_attach I]
  refine Finset.sum_le_sum fun i _ => ?_
  have he (j : I) : rowLen P i * rowLen P j * pair P i j ≤
      2 * (|P i j| * rowLen P j) + if j = i then rowLen P i ^ 2 else 0 := by
    by_cases hi : j = i
    · subst j
      simp [pair,off,flag,sq]
      exact mul_nonneg (abs_nonneg _) (row_nn _ _)
    have h : (i : Fin n) ≠ j := fun h' => hi (Subtype.ext h'.symm)
    simp only [hi,h,pair,off,flag,↓reduceIte,add_zero]
    rcases (row_nn P i).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (row_nn _ _))
    field_simp
    exact le_rfl
  refine (Finset.sum_le_sum fun j _ => he j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  apply add_le_add_left

  have h := Real.sum_mul_le_sqrt_mul_sqrt I (fun j => |P i j|) (rowLen P)
  simp only [sq_abs] at h
  have ht : ∑ j ∈ I, P i j ^ 2 ≤ ∑ j, P i j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hh := h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _))
  rw [← Finset.sum_attach I] at hh
  rw [mul_left_comm (rowLen P i)]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

def pick (a : Fin k → I) : Fin k → Fin n := fun i => a i

def budget (k : ℕ) (K d s : ℝ) :=
  (k:ℝ) * ((d+s) * K^(k-1)) + k * ((k:ℝ) * ((K * (2 * Real.sqrt s) + s) * K^(k-2)))

theorem sum_bound (k : ℕ) {K : ℝ} (hK : total P I ≤ K) :
    (∑ a : Fin k → I, wt P (pick I a) * charge P (pick I a)) ≤
      budget k K (diagSum P I) (squares P I) := by
  let w : I → ℝ := fun i => rowLen P i
  have hw : ∑ i, w i = total P I := Finset.sum_attach I (rowLen P)
  have h0 := total_nn P I
  have hk := h0.trans hK
  simp only [charge,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  unfold budget
  apply add_le_add
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => (diagSum P I + squares P I) * K^(k-1)) ?_).trans_eq
      (by simp)
    intro i _
    change ∑ a : Fin k → I, (∏ l, w (a l)) * (fun x : I => fee P x) (a i) ≤ _
    rw [slot (fun _ => w) (fun x : I => fee P x) i, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hw]
    exact mul_le_mul (fee_bound P I) (pow_le_pow_left₀ h0 hK _)
      (pow_nonneg h0 _) (add_nonneg (diagSum_nn P I) (squares_nn P I))
  · let B := (K * (2 * Real.sqrt (squares P I)) + squares P I) * K^(k-2)
    have hb : 0 ≤ B := by have := squares_nn P I; unfold B; positivity
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => k * B) ?_).trans_eq (by simp [B])
    intro i _
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => B) ?_).trans_eq (by simp)
    intro j _
    by_cases h : i = j
    · simpa [h] using hb
    simp only [ite_eq_right h]
    rw [show (∑ a : Fin k → I, wt P (pick I a) * pair P (pick I a i) (pick I a j)) =
        _ from slot₂ w (fun x y : I => pair P x y) i j h,hw]
    refine mul_le_mul ((pair_bound P I).trans ?_) (pow_le_pow_left₀ h0 hK _)
      (pow_nonneg h0 _) (add_nonneg (by positivity) (squares_nn P I))
    exact add_le_add (mul_le_mul_of_nonneg_right hK (by positivity)) le_rfl

end Diagonal.Transition.Crossing
