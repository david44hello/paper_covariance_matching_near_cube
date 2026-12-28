-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.Fiber

/-- Extend a logarithmic secant through a point of threefold density drop.
Positivity at the two endpoints forces positivity at the intermediate point. -/
theorem log_secant_drop {q : ℝ → ℝ}
    (hc : ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)))
    {a b x : ℝ} (hab : a < b) (hbx : b ≤ x)
    (ha : 0 < q a) (hx : 0 < q x) (hdrop : 3 * q b ≤ q a) :
    (x - a) * Real.log 3 ≤
      (b - a) * (Real.log (q a) - Real.log (q x)) := by
  have hxa : 0 < x - a := sub_pos.mpr (hab.trans_le hbx)
  let u := (b - a) / (x - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hab.le) hxa.le
  have hu' : u ≤ 1 := by
    change (b - a) / (x - a) ≤ 1
    rw [div_le_iff₀ hxa]
    linarith only [hbx]
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  have hsum : u + (1 - u) = 1 := by ring
  have hum : u * (x - a) = b - a := div_mul_cancel₀ _ hxa.ne'
  have hpt : u • x + (1 - u) • a = b := by
    simp only [smul_eq_mul]
    linarith only [hum]
  have hb : 0 < q b := by
    rw [← hpt]
    exact hc.1 hx ha hu hv hsum
  have hconc : u * Real.log (q x) + (1 - u) * Real.log (q a) ≤
      Real.log (q b) := by
    rw [← hpt]
    exact hc.2 hx ha hu hv hsum
  have hlog := Real.log_le_log
    (mul_pos (by norm_num : (0 : ℝ) < 3) hb) hdrop
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hb.ne'] at hlog
  have hd : Real.log 3 ≤ u * (Real.log (q a) - Real.log (q x)) := by
    linarith only [hconc, hlog]
  calc
    _ ≤ (x - a) * (u * (Real.log (q a) - Real.log (q x))) :=
      mul_le_mul_of_nonneg_left hd hxa.le
    _ = _ := by rw [← mul_assoc, mul_comm (x - a) u, hum]

/-- The pointwise exponential tail bound in the strip secant argument of §9.
This includes the case where the density vanishes at `b`. -/
theorem strip_secant {q : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ q x)
    (hc : ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)))
    (hu : ∀ x, q x ≤ 1)
    {r B a b t : ℝ} (hB : 0 < B)
    (ha : r - 4 * B ≤ a) (har : a ≤ r)
    (hrb : r < b) (hb : b ≤ r + 4 * B)
    (hqa : 3 / 4 ≤ q a) (hqb : q b ≤ 1 / 4) :
    q (r + t) ≤ 3 * Real.exp (-(Real.log 3 / 8) * t / B) := by
  rcases (hn (r + t)).eq_or_lt with hx | hx
  · rw [← hx]
    positivity
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hxlog : Real.log (q (r + t)) ≤ 0 :=
    Real.log_nonpos hx.le (hu _)
  suffices h : Real.log (q (r + t)) ≤
      Real.log 3 + -(Real.log 3 / 8) * t / B by
    have he := Real.exp_le_exp.mpr h
    rwa [Real.exp_add, Real.exp_log hx,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] at he
  rw [add_comm (Real.log 3), ← sub_le_iff_le_add, le_div_iff₀ hB]
  rcases le_total (r + t) b with hnear | hfar
  · have htB : t ≤ 4 * B := by linarith only [hnear, hb]
    linarith only [mul_le_mul_of_nonneg_left htB h3.le,
      mul_nonpos_of_nonpos_of_nonneg hxlog hB.le, mul_pos h3 hB]
  · have hab : a < b := har.trans_lt hrb
    have ha0 : 0 < q a := by linarith only [hqa]
    have hdrop : 3 * q b ≤ q a := by linarith only [hqa, hqb]
    have hsec := log_secant_drop hc hab hfar ha0 hx hdrop
    have halog : Real.log (q a) ≤ 0 := Real.log_nonpos ha0.le (hu a)
    have htail : t * Real.log 3 ≤ 8 * B * (-Real.log (q (r + t))) := by
      calc
        _ ≤ (r + t - a) * Real.log 3 :=
          mul_le_mul_of_nonneg_right (by linarith only [har]) h3.le
        _ ≤ (b - a) * (Real.log (q a) - Real.log (q (r + t))) := hsec
        _ ≤ (b - a) * (-Real.log (q (r + t))) :=
          mul_le_mul_of_nonneg_left (by linarith only [halog])
            (sub_nonneg.mpr hab.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith only [ha, hb]) (neg_nonneg.mpr hxlog)
    linarith only [htail, mul_pos h3 hB]

end Diagonal.Fiber
