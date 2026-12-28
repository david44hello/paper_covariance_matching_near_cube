-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroRates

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

theorem basic :
    ∀ᶠ n in atTop, a n ≤ entropyScale (a n) ∧ 0 ≤ G (f n) ∧
      G (f n) ≤ 55 * entropyScale (a n) := by
  filter_upwards [good h.small h.tail,gap_order h.small h.tail] with n hn hg
  have hl : order n (a n) ≤ entropyScale (a n) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hn.pos.le
  refine ⟨?_,?_,hg.2.trans (mul_le_mul_of_nonneg_left hl (by norm_num))⟩
  · linarith [hn.negligible,hn.pos]
  linarith [hn.nonneg,hg.1]

theorem cost_bound : ∀ᶠ n in atTop, Envelope.cost (f n) (A n) ≤ 60 * entropyScale (a n) := by
  filter_upwards [cost_eq h.small h.tail,h.basic,h.small.1] with n he hb ha
  have hp := sub_pos.mpr ha.2
  have hh : Real.sqrt (Real.exp (2 * Real.log (1 - a n) - G (f n))) =
      (1 - a n) * Real.exp (-(G (f n)/2)) := by
    rw [show 2 * Real.log (1 - a n) - G (f n) =
      (Real.log (1-a n) + -(G (f n)/2)) + (Real.log (1-a n) + -(G (f n)/2)) by ring,
      Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le,Real.exp_add,Real.exp_log hp]
  have hu : Real.exp (-(G (f n)/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hb.2.1])
  have hl := Real.add_one_le_exp (-(G (f n)/2))
  rw [he,hh,abs_of_nonpos (by nlinarith [ha.1,mul_le_of_le_one_right hp.le hu])]
  nlinarith only [hl,hb.1,hb.2.2,ha.1,mul_le_of_le_one_right ha.1.le hu]

theorem tv_escape :
    ∀ᶠ n in atTop, ∀ O : Frame n, Matched (f n) O →
      tv (f n) (reference O) = ∫ x in (O '' Q n)ᶜ, f n x := by
  filter_upwards [h.basic,(cap_law h.tail).1,(cap_law h.tail).2] with n hg hu hi O ho
  have hh : 1 - tv (f n) (reference O) = survival (f n) O := by
    obtain ⟨S,hS,hf⟩ := hu
    have he := (matched_iff hi.2.1 O).mp ho
    have hI := hi.2.1
    have hG := hg.2.1
    rw [hf] at hI hG ⊢
    rw [overlap_one hS.1 hI O he,min_eq_left (Real.one_le_exp_iff.mpr (by positivity)),one_mul]
  have hm := integral_add_compl (img_meas O) hi.1.integrable
  rw [hi.1.mass] at hm
  unfold survival at hh
  linarith

theorem close_tv :
    ∀ᶠ n in atTop, ∀ O : Frame n, Matched (f n) O →
      (∫ x in (O '' Q n)ᶜ, f n x) ≤ 2 * dimensionless f n →
      tv (cube n) (reference (O.trans (A n).symm)) ≤ 3 * dimensionless f n := by
  filter_upwards [h.tv_escape,h.tail,h.basic,h.negligible.eventually_le_const zero_lt_one,h.pos]
    with n ht hn hb he hp O ho ho'
  have hdist := (ht O ho).le.trans ho'
  rw [hn.2.2.2.2,linear_image_density,tv_map] at hdist
  refine (triangle hn.1 hn.2.1 _).trans ?_
  linarith [hb.1,(div_le_iff₀ hp).mp he]

def diagonal (a t : ℕ → ℝ) (f : Family) (K : ℝ) (n : ℕ) :=
  |(n:ℝ) * r a t n| + |(n:ℝ) * q a t n| + (K * dimensionless f n)^2

def remainder (a t : ℕ → ℝ) (f : Family) (K : ℝ) (n : ℕ) :=
  crossingConst * (diagonal a t f K n + (K * dimensionless f n)^2) +
    60 * entropyScale (a n)

def error (a t : ℕ → ℝ) (f : Family) (K : ℝ) (n : ℕ) :=
  |1 - Real.sqrt n * loss a t n / 2 / dimensionless f n| +
    diagonal a t f K n / dimensionless f n + remainder a t f K n / dimensionless f n

theorem negligible_sq (K : ℝ) :
    Tendsto (fun n => (K * dimensionless f n)^2 / dimensionless f n) atTop (𝓝 0) := by
  have ht := h.tend.const_mul (K^2)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.pos] with n hn
  field_simp

theorem negligible_diag (K : ℝ) :
    Tendsto (fun n => diagonal a t f K n / dimensionless f n) atTop (𝓝 0) := by
  have ht := (h.r_scaled.abs.add h.q_scaled.abs).add (h.negligible_sq K)
  rw [abs_zero,zero_add,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [h.pos] with n hn
  simp only [diagonal,abs_div,abs_of_pos hn,add_div]

theorem negligible_rem (K : ℝ) :
    Tendsto (fun n => remainder a t f K n / dimensionless f n) atTop (𝓝 0) := by
  have ht := (((h.negligible_diag K).add (h.negligible_sq K)).const_mul crossingConst).add
    (h.negligible.const_mul 60)
  simp only [zero_add,mul_zero] at ht
  simpa only [remainder,add_div,mul_div_assoc] using ht

theorem error_limit (K : ℝ) : Tendsto (error a t f K) atTop (𝓝 0) := by
  have ht := (((h.loss_scaled.const_sub 1).abs).add (h.negligible_diag K)).add (h.negligible_rem K)
  unfold error
  simpa only [sub_self,abs_zero,zero_add] using ht

end Endpoint
end Diagonal.Transition.Crossing
