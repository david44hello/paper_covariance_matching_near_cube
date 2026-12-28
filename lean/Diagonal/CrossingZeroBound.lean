-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZero

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

/-! Two-term inclusion-exclusion on the relative scale. The total size of
the perturbation belongs in the error bound even when it tends to zero. -/

variable (P : Sq n) (I : Finset (Fin n))

theorem squares_le : squares P I ≤ total P I ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg (s := I) (f := rowLen P) (fun _ _ => row_nn _ _)

theorem second_bound {K : ℝ} (hK : total P I ≤ K) :
    mom P I 2 ≤ (4 * Real.exp (1/2)) * K^2 := by
  have hk := (total_nn P I).trans hK
  let w := fun i : I => rowLen P i / K
  let T := fun x => ∑ i : I, w i * U P i x
  have ht : Continuous T := by unfold T; fun_prop
  have hw (i : I) : 0 ≤ w i := div_nonneg (row_nn _ _) hk
  have hw' : ∑ i, w i ≤ 1 := by
    unfold w
    rw [← Finset.sum_div, show (∑ i : I, rowLen P i) = total P I from Finset.sum_attach I _]
    rcases hk.eq_or_lt with h|h
    · simp [← h]
    exact (div_le_iff₀ h).mpr (by rw [one_mul];exact hK)
  have he (x) : intensity P I x = K * T x := by
    unfold intensity T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w
    rw [← mul_assoc]
    rcases hk.eq_or_lt with h|h
    · have hz : rowLen P i = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ => row_nn P j) i.property).trans (hK.trans_eq h.symm))
        (row_nn P i)
      rw [← U_mul, hz,← h]; ring
    rw [mul_div_cancel₀ _ h.ne',mul_comm,U_mul]
  have hm : avg (fun x => Real.exp (T x)) ≤ 2 * Real.exp (1/2) := by
    simpa only [T,one_pow] using mgf_sum P (fun i : I => i.val) w hw hw'
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*K^2 by positivity)
  rw [← avg_mul] at hh
  refine (avg_mono (good_cont (by fun_prop)) (good_cont (by fun_prop)) ?_).trans
    (hh.trans_eq (by ring))
  intro x _
  have hp : 0 ≤ T x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (U_nn _ _ _)
  have hu := Real.pow_div_factorial_le_exp _ hp 2
  norm_num [Nat.factorial] at hu
  rw [he,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg K)]

def crossingConst := 4 * C 1 + 8 * C 2 + 2 * Real.exp (1/2)
theorem crossingConst_pos : 0 < crossingConst := by unfold crossingConst C; positivity

theorem relative_error {K : ℝ} (hK : total P I ≤ K) (hK' : K ≤ 1) :
    |1 - avg (zero P I) - avg (intensity P I)| ≤
      crossingConst * (diagSum P I + K^2) := by
  have hk := (total_nn P I).trans hK
  have hd := diagSum_nn P I
  have hs := squares_nn P I
  have hsq := (squares_le P I).trans (pow_le_pow_left₀ (total_nn _ _) hK 2)
  have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hk,hsq⟩) hk
  have h₁ : budget 1 K (diagSum P I) (squares P I) ≤ 4*(diagSum P I + K^2) := by
    norm_num [budget]; linarith
  have h₂ : budget 2 K (diagSum P I) (squares P I) ≤ 16*(diagSum P I + K^2) := by
    norm_num [budget]
    linarith [mul_le_of_le_one_right (add_nonneg hd hs) hK']
  have ha : |fac P I 1 - avg (intensity P I)| ≤ 4*(diagSum P I + K^2) * C 1 := by
    have h := (factorial_error P I 1 hK).trans (mul_le_mul_of_nonneg_right h₁ C_nn)
    simpa only [fac,factorials,pow_one] using h
  have hb : fac P I 2 - mom P I 2 ≤ 16*(diagSum P I + K^2) * C 2 :=
    ((abs_le.mp (factorial_error P I 2 hK)).2).trans (mul_le_mul_of_nonneg_right h₂ C_nn)
  have h := bonferroni P I 1
  have hz : fac P I 0 = 1 := by simp [fac,factorials,avg_const]
  norm_num [partialSum,Finset.sum_range_succ,coeff,Nat.factorial,hz] at h
  have hm := second_bound P I hK
  unfold crossingConst
  rw [abs_le] at ha h ⊢
  constructor <;> linarith [mul_nonneg (Real.exp_pos (1/2)).le hd]

end Diagonal.Transition.Crossing
