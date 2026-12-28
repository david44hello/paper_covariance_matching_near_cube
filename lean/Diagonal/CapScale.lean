-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Transition
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.CapScale

open Diagonal.Transition

/-- The cap probabilities in the sharpness construction of §15. -/
def rate (b : ℝ) : ℕ → ℝ :=
  if 0 < b then (fun n : ℕ => 2 * b / (Real.sqrt n * Real.log n))
  else (fun n : ℕ => 1 / (n : ℝ))

theorem small_of_pos {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0)) : small a :=
  ⟨ha.and (ha0.eventually_lt_const zero_lt_one), ha0⟩

private theorem cast_top :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem sqrt_top :
    Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp cast_top

private theorem log_top :
    Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp cast_top

private theorem log_over_self {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => Real.log (x n) / x n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx

/-- For positive b the leading term of log(1/aₙ) is log(n)/2. -/
theorem rate_log {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log (1 / rate b n) / Real.log n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hc : Tendsto (fun n : ℕ => Real.log (2 * b) / Real.log n)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_top
  have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    (log_over_self log_top)).sub hc
  rw [add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [cast_top.eventually (eventually_gt_atTop 1)] with n hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hs := Real.sqrt_pos_of_pos hn0
  have hl := Real.log_pos hn
  have hb' : 0 < 2 * b := by positivity
  rw [rate, ite_eq_left hb, one_div_div,
    Real.log_div (mul_pos hs hl).ne' hb'.ne',
    Real.log_mul hs.ne' hl.ne', Real.log_sqrt hn0.le,
    sub_div, add_div, div_right_comm (Real.log n) 2 (Real.log n),
    div_self hl.ne']

/-- Both concrete choices satisfy the smallness, moderate deviation
and prescribed scale conditions. -/
theorem rate_spec {b : ℝ} (hb : 0 ≤ b) :
    small (rate b) ∧ moderate (rate b) ∧
    Tendsto (fun n => scale n (rate b n)) atTop (𝓝 b) := by
  rcases hb.eq_or_lt with h | h
  · subst b
    unfold rate
    rw [ite_eq_right (lt_irrefl (0 : ℝ))]
    have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop cast_top
    refine ⟨small_of_pos ?_ hz, ?_, ?_⟩
    · filter_upwards [cast_top.eventually (eventually_gt_atTop 0)] with n hn
      exact one_div_pos.mpr hn
    · unfold moderate
      simpa only [one_div_one_div] using log_over_self cast_top
    · have ht := (log_over_self sqrt_top).const_mul 2
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [cast_top.eventually (eventually_gt_atTop 0)] with n hn
      have hs := Real.sqrt_pos_of_pos hn
      have he : Real.sqrt n * (1 / (n : ℝ)) = 1 / Real.sqrt n := by
        rw [← div_eq_mul_one_div, div_eq_div_iff hn.ne' hs.ne',
          Real.mul_self_sqrt hn.le, one_mul]
      rw [scale, one_div_one_div, he, Real.log_sqrt hn.le]
      ring
  · have ht := sqrt_top.atTop_mul_atTop₀ log_top
    have hz : Tendsto (rate b) atTop (𝓝 0) := by
      rw [rate, ite_eq_left h]
      exact tendsto_const_nhds.div_atTop ht
    have hp : ∀ᶠ n in atTop, 0 < rate b n := by
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
      rw [rate, ite_eq_left h]
      exact div_pos (by positivity) hn
    have hr := rate_log h
    have hm := hr.mul (log_over_self cast_top)
    have hs := hr.const_mul (2 * b)
    rw [mul_zero] at hm
    rw [show 2 * b * (1 / 2) = b by ring] at hs
    refine ⟨small_of_pos hp hz, ?_, hs.congr' ?_⟩
    · unfold moderate
      refine hm.congr' ?_
      filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
      exact div_mul_div_cancel₀ hn.ne'
    · filter_upwards [sqrt_top.eventually (eventually_gt_atTop 0)] with n hn
      have he : Real.sqrt n * rate b n = 2 * b / Real.log n := by
        rw [rate, ite_eq_left h, ← mul_div_assoc, mul_div_mul_left _ _ hn.ne']
      rw [scale, he]
      ring

theorem exists_rate {b : ℝ} (hb : 0 ≤ b) :
    ∃ a : ℕ → ℝ, small a ∧ moderate a ∧
      Tendsto (fun n => scale n (a n)) atTop (𝓝 b) :=
  ⟨rate b, rate_spec hb⟩

theorem small_of_ratio {a d : ℕ → ℝ} (ha : small a)
    (hr : ratio d a) : small d := by
  unfold ratio at hr
  have h := hr.mul ha.2
  rw [mul_zero] at h
  refine small_of_pos ?_ (h.congr' ?_)
  · filter_upwards [ha.1, hr.eventually_const_lt zero_lt_one] with n hn hd
    exact (div_pos_iff_of_pos_right hn.1).mp hd
  · filter_upwards [ha.1] with n hn
    exact div_mul_cancel₀ _ hn.1.ne'

theorem log_inv_atTop {a : ℕ → ℝ} (ha : small a) :
    Tendsto (fun n => Real.log (1 / a n)) atTop atTop := by
  have ht : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, ha.1.mono fun _ hn => hn.1⟩
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)

/-- Asymptotic equivalence survives taking logarithms of reciprocals. -/
theorem log_ratio {a d : ℕ → ℝ} (ha : small a) (hr : ratio d a) :
    ratio (fun n => Real.log (1 / d n))
      (fun n => Real.log (1 / a n)) := by
  unfold ratio at hr ⊢
  have hl := log_inv_atTop ha
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hr.log one_ne_zero).div_atTop hl)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [ha.1, hr.eventually_const_lt zero_lt_one] with n hn hd
  have hp := Real.log_pos (one_lt_one_div hn.1 hn.2)
  have he : Real.log (1 / d n) =
      Real.log (1 / a n) - Real.log (d n / a n) := by
    rw [← Real.log_div (one_div_pos.mpr hn.1).ne' hd.ne',
      div_div_div_cancel_right₀ hn.1.ne']
  rw [he, sub_div, div_self hp.ne']

theorem moderate_of_ratio {a d : ℕ → ℝ} (ha : small a)
    (hm : moderate a) (hr : ratio d a) : moderate d := by
  have hl := log_ratio ha hr
  unfold ratio at hl
  unfold moderate at hm ⊢
  have h := hl.mul hm
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [ha.1] with n hn
  exact div_mul_div_cancel₀ (Real.log_pos (one_lt_one_div hn.1 hn.2)).ne'

theorem entropyScale_ratio {a d : ℕ → ℝ} (ha : small a)
    (hr : ratio d a) :
    ratio (fun n => entropyScale (d n))
      (fun n => entropyScale (a n)) := by
  have hl := log_ratio ha hr
  unfold ratio at hr hl ⊢
  have h := hr.mul hl
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact div_mul_div_comm (d n) (a n)
    (Real.log (1 / d n)) (Real.log (1 / a n))

theorem scale_eq (n : ℕ) (x : ℝ) :
    scale n x = Real.sqrt n * entropyScale x :=
  mul_assoc _ _ _

/-- Transfer of the scale limit, including the endpoint b = 0. -/
theorem scale_of_ratio {a d : ℕ → ℝ} {b : ℝ} (ha : small a)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b))
    (hr : ratio d a) :
    Tendsto (fun n => scale n (d n)) atTop (𝓝 b) := by
  have he := entropyScale_ratio ha hr
  unfold ratio at he
  have h := hs.mul he
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [ha.1] with n hn
  have hp : entropyScale (a n) ≠ 0 :=
    (mul_pos hn.1 (Real.log_pos (one_lt_one_div hn.1 hn.2))).ne'
  rw [scale_eq, scale_eq, mul_assoc, mul_div_cancel₀ _ hp]

/-- General transfer from an eventually positive null sequence. -/
theorem transfer {a d : ℕ → ℝ} {b : ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b))
    (hr : Tendsto (fun n => d n / a n) atTop (𝓝 1)) :
    Tendsto (fun n => scale n (d n)) atTop (𝓝 b) ∧
    Tendsto (fun n => entropyScale (d n) / entropyScale (a n))
      atTop (𝓝 1) := by
  have hsmall := small_of_pos ha ha0
  exact ⟨scale_of_ratio hsmall hs hr, entropyScale_ratio hsmall hr⟩

/-- The conclusions available when the actual distances are asymptotic
to the concrete cap probabilities. -/
theorem rate_transfer {b : ℝ} (hb : 0 ≤ b) {d : ℕ → ℝ}
    (hr : ratio d (rate b)) :
    small d ∧ moderate d ∧
    Tendsto (fun n => scale n (d n)) atTop (𝓝 b) ∧
    ratio (fun n => entropyScale (d n))
      (fun n => entropyScale (rate b n)) := by
  obtain ⟨ha, hm, hs⟩ := rate_spec hb
  exact ⟨small_of_ratio ha hr, moderate_of_ratio ha hm hr,
    scale_of_ratio ha hs hr, entropyScale_ratio ha hr⟩

end Diagonal.CapScale
