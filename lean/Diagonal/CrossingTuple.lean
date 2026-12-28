-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

/-- Off-diagonal row and half the corresponding absolute shift. -/
def off (P : Sq n) (i : Fin n) : V n := fun j => if i = j then 0 else P i j
def L (P : Sq n) (i : Fin n) (x : V n) := |off P i ⬝ᵥ x| / 2
def D (P : Sq n) (i : Fin n) (x : V n) := flag (1 < |x i + P i ⬝ᵥ x|)
def joint (P : Sq n) (a : Fin k → Fin n) (x : V n) := ∏ i, D P (a i) x

def radiusJ (P : Sq n) (a : Fin k → Fin n) (i : Fin k) :=
  |P (a i) (a i)| + 2 * ∑ j, |off P (a i) (a j)|

variable (P : Sq n) (a : Fin k → Fin n)

theorem row_nn (i : Fin n) : 0 ≤ rowLen P i := Real.sqrt_nonneg _
theorem entry_le (i j : Fin n) : |P i j| ≤ rowLen P i := Match.entry_row _ _ _
theorem off_le (i j : Fin n) : |off P i j| ≤ rowLen P i := by
  unfold off
  split
  · simpa using row_nn P i
  · exact entry_le P i j

theorem off_sq (i : Fin n) : off P i ⬝ᵥ off P i ≤ rowLen P i ^ 2 := by
  rw [rowLen, Real.sq_sqrt (by positivity), dotProduct]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold off
  split <;> simp [sq, mul_self_nonneg]

theorem split_diag (i : Fin n) (x : V n) :
    P i ⬝ᵥ x = P i i * x i + off P i ⬝ᵥ x := by
  have he : P i = Pi.single i (P i i) + off P i := by
    ext j
    by_cases h : i = j
    · subst j; simp [off]
    · simp [off, h, Ne.symm h]
  calc
    _ = (Pi.single i (P i i) + off P i) ⬝ᵥ x := congrArg (· ⬝ᵥ x) he
    _ = _ := by simp [add_dotProduct, single_dotProduct]

@[fun_prop] theorem L_cont (i : Fin n) : Continuous (L P i) := by
  unfold L dotProduct
  fun_prop

theorem L_nn (i : Fin n) (x : V n) : 0 ≤ L P i x := by unfold L; positivity

theorem D_meas (i : Fin n) : Measurable (D P i) := by
  unfold D flag dotProduct
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    measurable_const measurable_const

theorem joint_good : Good (joint P a) := by
  apply good_bdd (K := 1)
  · exact Finset.measurable_prod _ fun i _ => D_meas P (a i)
  intro x
  have hh (i : Fin k) : D P (a i) x ∈ Icc (0:ℝ) 1 := flag_mem _
  unfold joint
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hh i).1)]
  exact (Finset.prod_le_prod₀ (fun i _ => (hh i).1) (fun i _ => (hh i).2)).trans_eq (by simp)

theorem D_good_mix (x : V n) (J : Finset (Fin n)) :
    Good (fun y => joint P a (mix J x y)) := by
  apply good_bdd (K := 1)
  · have h : Measurable (mix J x) := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i ∈ J
      · simpa [mix, hi] using (measurable_pi_apply (X := fun _ : Fin n => ℝ) i)
      · simp [mix, hi]
    exact (Finset.measurable_prod _ fun i _ => D_meas P (a i)).comp h
  intro y
  have hh (i : Fin k) : D P (a i) (mix J x y) ∈ Icc (0:ℝ) 1 := flag_mem _
  unfold joint
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hh i).1)]
  exact (Finset.prod_le_prod₀ (fun i _ => (hh i).1) (fun i _ => (hh i).2)).trans_eq (by simp)

theorem flag_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    flag p ≤ flag q := by unfold flag; split_ifs <;> norm_num; tauto

def selected := Finset.univ.image a

theorem dist_mix (ha : Function.Injective a)
    {x y : V n} (hx : x ∈ Q n) (hy : y ∈ Q n) (i : Fin k) :
    |(mix (selected a) x y (a i) + P (a i) ⬝ᵥ mix (selected a) x y) -
      (y (a i) + off P (a i) ⬝ᵥ x)| ≤ radiusJ P a i := by
  let z := mix (selected a) x y
  have hz : z (a i) = y (a i) := by simp [z, mix, selected]
  have he : off P (a i) ⬝ᵥ (z-x) = ∑ j, off P (a i) (a j) * (z-x) (a j) := by
    rw [dotProduct, ← Finset.sum_image (f := fun j => off P (a i) j * (z-x) j) ha.injOn]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    simp [z, mix, selected, hj]
  change |(z (a i) + P (a i) ⬝ᵥ z) - _| ≤ _
  rw [split_diag, hz, add_sub_add_left_eq_sub, add_sub_assoc, ← dotProduct_sub, he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy _)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hz' : z (a j) = y (a j) := by simp [z, mix, selected]
  rw [Pi.sub_apply, hz']
  exact (abs_sub _ _).trans (by linarith [hx (a j),hy (a j)])

theorem indep (ha : Function.Injective a) (g : Fin k → ℝ → ℝ) :
    avg (fun y => ∏ i, g i (y (a i))) = ∏ i, ∫ t, g i t * Linear.box t := by
  let h : Fin n → ℝ → ℝ := Function.extend a g (fun _ _ => 1)
  have he (i : Fin k) : h (a i) = g i := ha.extend_apply _ _ _
  have ho (i : Fin n) (hi : i ∉ selected a) : h i = fun _ => 1 := by
    have h' : ¬∃ j, a j = i := by simpa [selected] using hi
    simp [h, h']
  have hp (y : V n) : (∏ j, h j (y j)) = ∏ i, g i (y (a i)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (selected a))
      (fun i _ hi => congrFun (ho i hi) (y i)), selected, Finset.prod_image ha.injOn]
    simp only [he]
  simp_rw [← hp]
  rw [avg, Linear.box_eq, ← Finset.prod_subset (Finset.subset_univ (selected a))
    (by intro i _ hi; rw [ho i hi]; exact Linear.box_one), selected, Finset.prod_image ha.injOn]
  simp only [he]

def compareJ (x : V n) (t : Fin k → ℝ) (y : V n) :=
  ∏ i, flag (t i < |y (a i) + off P (a i) ⬝ᵥ x|)

theorem compare_good (x : V n) (t : Fin k → ℝ) : Good (compareJ P a x t) := by
  apply good_bdd (K := 1)
  · unfold compareJ flag
    refine Finset.measurable_prod _ fun i _ => ?_
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
  intro y
  unfold compareJ
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (flag_mem _).1)]
  exact (Finset.prod_le_prod₀ (fun i _ => (flag_mem _).1) (fun i _ => (flag_mem _).2)).trans_eq (by simp)

theorem sandwich (ha : Function.Injective a) {x : V n} (hx : x ∈ Q n) :
    (∏ i, chance (1 + radiusJ P a i) (off P (a i) ⬝ᵥ x)) ≤
      avg (fun y => joint P a (mix (selected a) x y)) ∧
    avg (fun y => joint P a (mix (selected a) x y)) ≤
      ∏ i, chance (1 - radiusJ P a i) (off P (a i) ⬝ᵥ x) := by
  have he (t : Fin k → ℝ) : avg (compareJ P a x t) =
      ∏ i, chance (t i) (off P (a i) ⬝ᵥ x) :=
    indep a ha (fun i u => flag (t i < |u + off P (a i) ⬝ᵥ x|))
  rw [← he (fun i => 1 + radiusJ P a i), ← he (fun i => 1 - radiusJ P a i)]
  constructor
  · refine avg_mono (compare_good _ _ _ _) (D_good_mix _ _ _ _) fun y hy =>
      Finset.prod_le_prod₀ (fun i _ => (flag_mem _).1) fun i _ => flag_le fun h => ?_
    have hh := (abs_abs_sub_abs_le _ _).trans (dist_mix P a ha hx hy i)
    linarith only [h, (abs_le.mp hh).1]
  · refine avg_mono (D_good_mix _ _ _ _) (compare_good _ _ _ _) fun y hy =>
      Finset.prod_le_prod₀ (fun i _ => (flag_mem _).1) fun i _ => flag_le fun h => ?_
    have hh := (abs_abs_sub_abs_le _ _).trans (dist_mix P a ha hx hy i)
    linarith only [h, (abs_le.mp hh).2]

end Diagonal.Transition.Crossing
