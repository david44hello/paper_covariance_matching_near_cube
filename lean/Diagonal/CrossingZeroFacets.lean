-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroTV

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)
namespace Local

variable (P : Sq n) (i : Fin n)

theorem indicator_good : Good (D P i) := by
  refine good_bdd (D_meas _ _) (K:=1) fun x => ?_
  unfold D
  rw [abs_of_nonneg (flag_mem _).1]
  exact (flag_mem _).2

theorem individual_nn : 0 ≤ avg (D P i) :=
  integral_nonneg fun x => mul_nonneg (flag_mem _).1 ((cube_isLaw n).nonneg x)

theorem first_exact (I : Finset (Fin n)) :
    fac P I 1 = ∑ i ∈ I, avg (D P i) := by
  have he (x : V n) : factorials (count P I x) 1 = ∑ i ∈ I, D P i x := by
    rw [← Finset.sum_attach I (fun i => D P i x)]
    simp only [D,flag,factorials,Nat.descFactorial_one,count,viol,Finset.sum_boole]
    rfl
  unfold fac
  simp_rw [he]
  exact avg_sum I (D P) (fun j _ => indicator_good _ _)

theorem diagonal_pos (h : rowLen P i ≤ 1) : P i i ≤ 2 * avg (D P i) := by
  rcases le_total (P i i) 0 with h'|h'
  · linarith [individual_nn P i]
  let c := P i i
  let a := 1+c
  have hc : 0 ≤ c := h'
  have hu : c ≤ 1 := (le_abs_self _).trans ((entry_le P i i).trans h)
  have ha : 0 < a := by unfold a; positivity
  have h0 (t g : ℝ) (ht : 0 ≤ t) : 1-t ≤ chance t g := by
    rw [chance_eq]
    have hm : max (min 1 (t-g) - max (-1) (-t-g)) 0 ≤ 2*t := by
      apply max_le
      · linarith [min_le_right 1 (t-g),le_max_right (-1) (-t-g)]
      · positivity
    linarith
  have he (x y : V n) : D P i (mix {i} x y) =
      flag (1/a < |y i + (off P i ⬝ᵥ x)/a|) := by
    have hy : off P i ⬝ᵥ mix {i} x y = off P i ⬝ᵥ x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j; simp [off]
      · simp [mix,Ne.symm hij]
    rw [D,split_diag,hy,show mix {i} x y i = y i by simp [mix]]
    have hf : y i + (P i i * y i + off P i ⬝ᵥ x) = a * (y i + (off P i ⬝ᵥ x)/a) := by
      rw [mul_add,mul_div_cancel₀ _ ha.ne']
      unfold a c
      ring
    unfold flag
    simp only [hf,abs_mul,abs_of_pos ha,div_lt_iff₀' ha]
  obtain ⟨hi,hh⟩ := resample {i} (indicator_good P i)
  have hb : 1-1/a ≤ avg (D P i) := by
    rw [← hh,← avg_const n (1-1/a)]
    refine avg_mono (good_cont continuous_const) hi fun x _ => ?_
    simp_rw [he]
    have hx := indep (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ u => flag (1/a < |u + (off P i ⬝ᵥ x)/a|))
    simp only [Fin.prod_univ_one] at hx
    rw [hx]
    exact h0 _ _ (by positivity)
  have ht : c/2 ≤ 1-1/a := by
    rw [le_sub_comm,div_le_iff₀ ha]
    unfold a
    nlinarith
  change c ≤ _
  linarith

theorem diag_le_total (I : Finset (Fin n)) : diagSum P I ≤ total P I :=
  Finset.sum_le_sum fun i _ => entry_le P i i

def pairC := 2 * Real.exp (1/2) + 8 * C 2
theorem pairC_pos : 0 < pairC := by unfold pairC C; positivity

/-- The total probability of pair crossings is quadratic, even if the
diagonal perturbations are comparable to the row lengths. -/
theorem pair_estimate (I : Finset (Fin n)) {K : ℝ} (hp : total P I ≤ K) (hk : K ≤ 1) :
    (1 / 2:ℝ) * fac P I 2 ≤ pairC * K^2 := by
  have hn := (total_nn P I).trans hp
  have hd := (diag_le_total P I).trans hp
  have hs := (squares_le P I).trans (pow_le_pow_left₀ (total_nn P I) hp 2)
  have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hn,hs⟩) hn
  have hb : budget 2 K (diagSum P I) (squares P I) ≤ 16*K^2 := by
    norm_num [budget]
    linarith [mul_le_mul_of_nonneg_right hd hn, mul_le_of_le_one_right (squares_nn P I) hk]
  have he : fac P I 2 - mom P I 2 ≤ 16*K^2*C 2 :=
    (abs_le.mp (factorial_error P I 2 hp)).2.trans (mul_le_mul_of_nonneg_right hb C_nn)
  unfold pairC
  linarith only [he,second_bound P I hp]

theorem fac_le (A : Frame n) (I : Finset (Fin n)) {K : ℝ}
    (hp : total (mat A - 1) I ≤ K) (hk : K ≤ 1) :
    fac (mat A-1) I 1 ≤ tv (cube n) (reference A) + pairC * K^2 := by
  have h := bonferroni (mat A - 1) I 1
  have hz : fac (mat A - 1) I 0 = 1 := by simp [fac,factorials,avg_const]
  norm_num [partialSum,Finset.sum_range_succ,coeff,Nat.factorial,hz] at h
  have hh := hit_le (identityFrame n) A I
  rw [CapOrder.perturb_eq] at hh
  linarith only [(abs_le.mp h).2,hh,occ_loss A,pair_estimate _ I hp hk]

end Local
end Diagonal.Transition.Crossing
