-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.TransitionRatio

variable {a : ℕ → ℝ} {b : ℝ}

theorem log_inv_atTop
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (1 / a n)) atTop atTop := by
  have ht : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0, ha⟩
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)

theorem log_scale {n : ℕ} {p : ℝ}
    (hn : 0 < (n : ℝ)) (hp : 0 < p)
    (hL : 0 < Real.log (1 / p)) :
    Real.log (scale n p) =
      Real.log n / 2 - Real.log (1 / p) + Real.log (Real.log (1 / p)) := by
  have hs := Real.sqrt_pos_of_pos hn
  have he : Real.log (1 / p) = -Real.log p := by
    rw [one_div, Real.log_inv]
  rw [scale, Real.log_mul (mul_pos hs hp).ne' hL.ne',
    Real.log_mul hs.ne' hp.ne', Real.log_sqrt hn.le, he, sub_neg_eq_add]

/-- Divide the logarithmic identity by Lₙ = log(1/aₙ) first.
Both log(bₙ)/Lₙ and log(Lₙ)/Lₙ tend to zero. -/
theorem tendsto_log_div_log_inv
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hb : 0 < b)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.log n / Real.log (1 / a n))
      atTop (𝓝 2) := by
  have hL := log_inv_atTop ha ha0
  have hB : Tendsto (fun n => Real.log (scale n (a n)) /
      Real.log (1 / a n)) atTop (𝓝 0) :=
    (hs.log hb.ne').div_atTop hL
  have hLL : Tendsto (fun n => Real.log (Real.log (1 / a n)) /
      Real.log (1 / a n)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have ht := ((hB.const_add 1).sub hLL).const_mul 2
  rw [add_zero, sub_zero, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [ha, hn.eventually (eventually_gt_atTop 0),
    hL.eventually (eventually_gt_atTop 0)] with n hp hn' hL'
  rw [log_scale hn' hp hL', add_div, sub_div, div_self hL'.ne']
  ring

/-- The logarithmic asymptotic used in the proof of Proposition 14.1. -/
theorem tendsto_log_inv_div_log
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hb : 0 < b)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b)) :
    Tendsto (fun n => Real.log (1 / a n) / Real.log n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_log_div_log_inv ha ha0 hb hs) (by norm_num)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact one_div_div (Real.log n) (Real.log (1 / a n))

/-- The moderate deviation hypothesis of §13 follows at positive
transition scale. -/
theorem tendsto_log_inv_div_nat
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hb : 0 < b)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b)) :
    Tendsto (fun n => Real.log (1 / a n) / (n : ℝ))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have ht := (tendsto_log_inv_div_log ha ha0 hb hs).mul hlog
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with n hn'
  exact div_mul_div_cancel₀ (Real.log_pos hn').ne'

end Diagonal.TransitionRatio
