-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderMatched
public import Diagonal.CrossingFrames
public import Diagonal.LinearProjection

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Envelope (rowLen shifts shiftMean)
open Crossing (avg avg_mono avg_sum avg_const avg_mul avg_add good_cont total diagSum intensity)

def SmallBall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} (u : V n), u ⬝ᵥ u = 1 →
    avg ({x | |u ⬝ᵥ x| ≤ r}.indicator (fun _ => 1)) ≤ ε

theorem shift_estimate (P : Sq n) (I : Finset (Fin n)) {ε r : ℝ} (_hε : 0 < ε)
    (hr : 0 < r) (hb : ∀ u : V n, u ⬝ᵥ u = 1 →
      avg ({x | |u ⬝ᵥ x| ≤ r}.indicator (fun _ => 1)) ≤ ε) :
    r * total P I * (shiftMean (Envelope.erase P I) - ε) ≤ 2 + diagSum P I := by
  let E := fun x => Real.exp (-intensity P I x)
  have ec : Continuous E := by unfold E; fun_prop
  have he (x) : E x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Crossing.intensity_nn _ _ _))
  have hv : shiftMean (Envelope.erase P I) = avg E := by
    simp only [shiftMean,avg,E,Crossing.intensity_eq, neg_div,mul_comm]
  rw [hv]
  let g (i : Fin n) (x : V n) := 2*Crossing.L P i x*E x + |P i i|
  have gc (i) : Continuous (g i) := by unfold g; fun_prop
  have hi (i : Fin n) : r*rowLen P i*(avg E - ε) ≤ avg (g i) := by
    let w := rowLen P i
    rcases (Crossing.row_nn P i).eq_or_lt with h|h
    · rw [← h,mul_zero,zero_mul,← avg_const n 0]
      exact avg_mono (good_cont continuous_const) (good_cont (gc i))
        fun x _ => add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Crossing.L_nn _ _ _))
          (Real.exp_pos _).le) (abs_nonneg _)
    let u := w⁻¹ • P i
    have hu : u ⬝ᵥ u = 1 := by
      have hw : 0 < w := h
      have hw2 : w^2 = P i ⬝ᵥ P i := by
        unfold w rowLen
        rw [Real.sq_sqrt (by positivity)]
        simp only [dotProduct,sq]
      unfold u
      rw [smul_dotProduct,dotProduct_smul,← hw2,smul_eq_mul,smul_eq_mul]
      field_simp
    let F := {x | |u ⬝ᵥ x| ≤ r}.indicator (fun _ => (1:ℝ))
    have hm : MeasurableSet {x | |u ⬝ᵥ x| ≤ r} :=
      measurableSet_le (Envelope.dot_cont _).abs.measurable measurable_const
    have hf : Crossing.Good F := Crossing.good_bdd (measurable_const.indicator hm)
      (K:=1) (fun x => by simp [F,indicator]; split <;> norm_num)
    have hpt (x : V n) (hx : x ∈ Q n) : r*w*E x ≤ r*w*F x + g i x := by
      have hw : 0 < w := h
      have hp : 0 < E x := Real.exp_pos _
      by_cases hz : |u ⬝ᵥ x| ≤ r
      · have hz' : F x = 1 := indicator_of_mem hz _
        rw [hz',mul_one]
        exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (by positivity) (he x))
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Crossing.L_nn _ _ _)) hp.le)
            (abs_nonneg _))
      have hz' : F x = 0 := indicator_of_notMem hz _
      rw [hz', mul_zero, zero_add]
      have hu' : r*w ≤ |P i ⬝ᵥ x| := by
        simp only [u,smul_dotProduct,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hw] at hz
        rw [mul_comm]
        exact (le_inv_mul_iff₀ hw).mp (le_of_not_ge hz)
      rw [Crossing.split_diag] at hu'
      have hx' := (abs_mul (P i i) (x i)).le.trans (mul_le_of_le_one_right (abs_nonneg _) (hx i))
      have hu'' := hu'.trans ((abs_add_le _ _).trans (add_le_add_left hx' _))
      unfold g Crossing.L
      linarith only [mul_le_mul_of_nonneg_right hu'' hp.le,
        mul_le_of_le_one_right (abs_nonneg (P i i)) (he x)]
    have hf' : Crossing.Good (fun x => r*w*F x) := by
      simp only [Crossing.Good,mul_assoc]
      exact (Integrable.const_mul hf w).const_mul r
    have ha := avg_mono (f:=fun x => r*w*E x) (g:=fun x => r*w*F x + g i x)
      (good_cont (by fun_prop)) (by
        simp only [Crossing.Good,add_mul]; exact Integrable.add hf' (good_cont (gc i))) hpt
    rw [avg_add hf' (good_cont (gc i)),avg_mul,avg_mul] at ha
    change r*w*(avg E-ε) ≤ _
    linarith only [ha,mul_le_mul_of_nonneg_left (show avg F ≤ ε from hb u hu)
      (show 0 ≤ r*w from mul_nonneg hr.le h.le)]
  have hsum := Finset.sum_le_sum (s:=I) fun i _ => hi i
  rw [← Finset.sum_mul,← Finset.mul_sum,← avg_sum I g (fun i _ => good_cont (gc i))] at hsum
  refine hsum.trans ?_
  rw [← avg_const n (2 + diagSum P I)]
  apply avg_mono (good_cont (continuous_finsetSum _ fun i _ => gc i)) (good_cont continuous_const)
  intro x _
  simp only [g,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,diagSum]
  have hI : ∑ i ∈ I, Crossing.L P i x = intensity P I x :=
    (Finset.sum_attach I (fun i => Crossing.L P i x)).symm
  rw [hI]
  have ht : intensity P I x * E x ≤ 1 := by
    rw [show E x = _ from Real.exp_neg _,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith [Real.add_one_le_exp (intensity P I x)]
  linarith

end Diagonal.Transition.CapOrder
