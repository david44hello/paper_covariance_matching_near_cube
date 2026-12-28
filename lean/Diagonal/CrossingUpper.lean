-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingOrient

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

variable {r q : ℕ → ℝ} {b K : ℝ}

theorem cutoff_zero {N : Dims} (hN : Goes N) :
    Tendsto (fun i => cutoff (N i)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (sqrt_top hN))

theorem regular_small {N : Dims} (hN : Goes N) (hr : Rates r q b)
    (R : ∀ i, Sq (N i)) (hg : ∀ᶠ i in atTop, gramForm (R i) (r (N i)) (q (N i)))
    (hk : ∀ᶠ i in atTop, total (R i) Finset.univ ≤ K) :
    Regular (N := N) R (fun i => Envelope.small (R i)) := by
  have hw : ∀ᶠ i in atTop, total (R i) (Envelope.small (R i)) ≤ K := by
    filter_upwards [hk] with i hi
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => row_nn _ _)).trans hi
  refine ⟨⟨K,hw⟩,fun δ hδ => ?_,?_⟩
  · filter_upwards [(cutoff_zero hN).eventually_le_const hδ] with i hi j hj
    exact (Finset.mem_filter.mp hj).2.trans hi
  · have hh := ((hr.orth.comp hN).abs.add (hr.nq.comp hN).abs).add
      ((cutoff_zero hN).mul_const K)
    simp only [abs_zero,zero_mul,zero_add] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => diagSum_nn _ _) ?_ hh
    filter_upwards [hw,hg] with i hi hi'
    refine (diag_le hi' _).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (show 0 ≤ cutoff (N i) by unfold cutoff; positivity))
    rw [total,Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2 (row_nn _ _)

theorem oriented_upper {N : Dims} (hN : Goes N) (hr : Rates r q b) (hb : 0 < b)
    (T O : ∀ i, Frame (N i))
    (hg : ∀ᶠ i in atTop, gramForm (perturb (T i) (O i)) (r (N i)) (q (N i)))
    (hk : ∀ᶠ i in atTop, total (perturb (T i) (O i)) Finset.univ ≤ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, hit (T i) (O i) ≤ Phi b + ε := by
  let R := fun i => perturb (T i) (O i)
  let I := fun i => Envelope.small (R i)
  let v := fun i => combined (R i) (I i)
  have hreg := regular_small hN hr R hg hk
  have hv : ∀ᶠ i in atTop, Real.sqrt (energy (v i)) ≤ K := by
    filter_upwards [hk] with i hi
    exact (combined_norm _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => row_nn _ _).trans hi)
  have hl (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, b ≤ -diagProj (v i) + δ := by
    have hd : Tendsto (fun i => diagSum (R i) (I i)) atTop (𝓝 0) := hreg.2.2
    have ht := (((hr.main.sub hr.sr).div_const 2).comp hN).sub
      (((cutoff_zero hN).mul_const (boundRow K * K)).add (hd.div_atTop (sqrt_top hN)))
    rw [sub_zero, mul_div_cancel_left₀ _ two_ne_zero, zero_mul, zero_add, sub_zero] at ht
    have hs := ((hr.r_zero.sub hr.nq).abs.comp hN)
    simp only [sub_zero,abs_zero] at hs
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self b hδ)),
      hs.eventually_le_const zero_lt_one,hg,hk] with i hi hi' hi'' hi'''
    have he := proj_loss hi'' hi''' hi'
    rw [mul_sub] at he
    unfold v I R
    simp only [Function.comp_apply] at hi
    linarith only [he,hi]
  filter_upwards [response_upper hN hb v hv hl (ε/2) (half_pos hε),
    crossings N hN T O I hreg (ε/2) (half_pos hε)] with i hi hi'
  have hh := (hi'.1.trans (add_le_add (combined_bound _ _) le_rfl)).trans
    (add_le_add hi le_rfl)
  linarith

end Diagonal.Transition.Crossing
