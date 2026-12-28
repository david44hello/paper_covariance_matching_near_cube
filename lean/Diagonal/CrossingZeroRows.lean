-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroCost

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
open Entries (r q)
open LogConcaveEntropy278.Affine (mat)
namespace Endpoint

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} (h : Endpoint a t A f)
include h

theorem compare (K : ℝ) :
    ∀ᶠ n in atTop, ∀ O : Frame n, Matched (f n) O → ∀ P : Sq n,
      gramForm P (r a t n) (q a t n) →
      hit (A n) O = avg (zero P Finset.univ) →
      total P Finset.univ ≤ K * dimensionless f n →
      diagSum P Finset.univ ≤ diagonal a t f K n ∧
      |tv (f n) (reference O) - avg (intensity P Finset.univ)| ≤ remainder a t f K n := by
  have ht := h.tend.const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,h.cost_bound,(cap_law h.tail).2]
    with n hK hc hi O ho P hg hh hp
  have hd : diagSum P Finset.univ ≤ diagonal a t f K n :=
    (diag_le hg _).trans (add_le_add le_rfl ((squares_le P _).trans
      (pow_le_pow_left₀ (total_nn P _) hp 2)))
  have hb := (relative_error P _ hp hK).trans (mul_le_mul_of_nonneg_left
    (add_le_add hd le_rfl) crossingConst_pos.le)
  have he := (tv_hit hi.1 (A n) (⟨O,ho⟩ : Choice (f n))).trans hc
  change |1 - tv (f n) (reference O) - hit (A n) O| ≤ _ at he
  rw [hh] at he
  refine ⟨hd,?_⟩
  unfold remainder
  rw [abs_le] at hb he ⊢
  constructor <;> linarith only [hb,he]

theorem signs (K : ℝ) : ∀ᶠ n in atTop,
    dimensionless f n * (1 - error a t f K n) ≤
      Real.sqrt n * loss a t n / 2 - diagonal a t f K n ∧
    remainder a t f K n ≤ error a t f K n * dimensionless f n := by
  filter_upwards [h.pos,h.entropy_pos] with n hp he
  have hd : 0 ≤ diagonal a t f K n := by unfold diagonal; positivity
  have hr : 0 ≤ remainder a t f K n := by
    unfold remainder
    exact add_nonneg (mul_nonneg crossingConst_pos.le (add_nonneg hd (sq_nonneg _))) (by positivity)
  have e : error a t f K n * dimensionless f n =
      |dimensionless f n - Real.sqrt n * loss a t n / 2| + diagonal a t f K n +
        remainder a t f K n := by
    rw [error,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne',
      ← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  have he' := le_abs_self (dimensionless f n - Real.sqrt n * loss a t n / 2)
  constructor
  · linarith only [he',e,hr]
  · rw [e]; exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) hd)

/-- Uniform relative comparison over all the matched frames with small escape.
Here the witness is the actual sum of all reoriented off-diagonal rows. -/
theorem rows {c : ℝ} (hc : 0 < c) (hr : LocalRows c) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ O : Frame n, Matched (f n) O →
        (∫ x in (O '' Q n)ᶜ, f n x) ≤ 2 * dimensionless f n →
        ∃ w : V n, dimensionless f n * (1-z n) ≤ |axis n ⬝ᵥ w| ∧
          absoluteProjection w / 2 - z n * dimensionless f n ≤
            ∫ x in (O '' Q n)ᶜ, f n x := by
  let K := c*3
  refine ⟨error a t f K,h.error_limit K,?_⟩
  have ht := h.tend.const_mul K
  rw [mul_zero] at ht
  filter_upwards [h.compare K,h.signs K,h.close_tv,h.tv_escape,Entries.eq_gram h.small h.tail,
    raw_match h.tail,(cap_law h.tail).2,ht.eventually_lt_const zero_lt_one,eventually_gt_atTop 0]
    with n hh hs htv he hg hm hl hK hn O ho ho'
  let U := O.trans (A n).symm
  have hU : Matched (raw n (t n)) U := hm O ((matched_iff hl.2.1 _).mp ho)
  obtain ⟨B,hB,hb⟩ := hr hn U
  let P := mat B - 1
  have hp : total P Finset.univ ≤ K * dimensionless f n := by
    have hv := hb.trans (mul_le_mul_of_nonneg_left (htv O ho ho') hc.le)
    rw [← mul_assoc] at hv
    exact (min_le_iff.mp hv).resolve_left (not_le.mpr hK)
  have hgram : gramForm P (r a t n) (q a t n) := by
    intro i j
    rw [show 1+P = mat B by unfold P; abel,gram_eq hU hB]
    exact hg i j
  have hhit : hit (A n) O = avg (zero P Finset.univ) := by
    rw [pull_hit,show hit (identityFrame n) U = hit (identityFrame n) B by rw [hit,hit,hB],
      hit_eq,perturb_eq]
  obtain ⟨hd,hcomp⟩ := hh O ho P hgram hhit hp
  refine ⟨combined P Finset.univ,hs.1.trans
    ((sub_le_sub le_rfl hd).trans (proj_all hn hgram)),?_⟩
  rw [← he O ho]
  have hj := proj_intensity P Finset.univ
  linarith only [hj,(abs_le.mp hcomp).1,hs.2]

end Endpoint

theorem zero_rows_of_local {c : ℝ} (hc : 0 < c) (hr : LocalRows c) : ZeroRows := by
  intro t A f h _
  obtain ⟨ha,hm,hs⟩ := CapScale.rate_spec (le_refl (0:ℝ))
  have he : Endpoint _ _ _ _ := ⟨ha,hm,h,dist_ratio hc hr ha h,hs⟩
  exact he.rows hc hr

end Diagonal.Transition.Crossing
