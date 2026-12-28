-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderSlope

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

variable {a b : ℕ → ℝ}

theorem at_quantile (ha : small a) (hm : moderate a)
    (h : ∀ᶠ n in atTop, 0 < b n ∧ 2*P n (b n) = a n) :
    Tendsto (fun n => b n/k a n) atTop (𝓝 1) := by
  have hp : Rate a a (-1) := by
    refine ⟨ha.1.mono fun _ h => h.1,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(ell_top ha).eventually (eventually_gt_atTop 0)] with n he
    unfold ell at *
    rw [one_div,Real.log_inv] at he ⊢
    rw [div_neg,div_self (by linarith : Real.log (a n) ≠ 0)]
  have hq := Rate.shift ha hp (by norm_num : (0:ℝ)<1/2)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hc zero_lt_one)
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hd
    have hr := large_rate ha hm h2 (x:=fun n => d*k a n) (scaled ha d)
    filter_upwards [Rate.lt ha hq hr (by nlinarith),h,
      (k_top ha).eventually (eventually_gt_atTop 0)] with n hl hn hk
    have hlt : d*k a n < b n := by
      by_contra! h'
      linarith only [P_anti n h',hn.2,hl]
    exact h1.trans ((lt_div_iff₀ hk).mpr hlt)
  · intro c hc
    have hr := large_rate ha hm (zero_lt_one.trans hc) (x:=fun n => c*k a n) (scaled ha c)
    filter_upwards [Rate.lt ha hr hq (by nlinarith),h,
      (k_top ha).eventually (eventually_gt_atTop 0)] with n hl hn hk
    rw [div_lt_iff₀ hk]
    by_contra! h'
    linarith only [P_anti n h',hn.2,hl]

theorem P_regular : ∀ᶠ n in atTop, LC (P n) ∧ ∀ x, HasDerivAt (P n) (-(-dP n x)) x := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ⟨P_lc n, fun x => by rw [neg_neg]; exact P_deriv hn x⟩

theorem shifted_P (ha : small a) (hm : moderate a)
    (hx : Tendsto (fun n => b n/k a n) atTop (𝓝 1)) (d : ℝ) (hd : 0 < d) :
    Tendsto (fun n => P n (b n+d)/P n (b n)) atTop (𝓝 1) := by
  have hr : Rates a P := fun hc => large_rate ha hm hc
  have hy := shift_scaled ha hx d
  have hs := (slope_limit (x:=fun n => b n+d) ha hr P_regular zero_lt_one hy).mul (w_zero ha hm)
  rw [mul_zero] at hs
  have ht := (hs.mul_const (-d)).rexp
  rw [zero_mul,Real.exp_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [(hr zero_lt_one hx).pos,(hr zero_lt_one (x:=fun n => b n+d) hy).pos,
      P_regular,(k_top ha).eventually (eventually_gt_atTop 0),
      (ell_top ha).eventually (eventually_gt_atTop 0)] with n h1 h2 hn hk he
    have hw : 0 < w a n := div_pos he hk
    have hh := hn.1.le_slope_of_hasDerivAt (x:=b n) (y:=b n+d) h1 h2
      (by linarith) ((hn.2 _).log h2.ne')
    rw [neg_neg,slope_def_field, add_sub_cancel_left,le_div_iff₀ hd] at hh
    rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos h2 h1),Real.log_exp,
      Real.log_div h2.ne' h1.ne',div_mul_cancel₀ _ hw.ne',neg_div]
    linarith
  · filter_upwards [(hr zero_lt_one hx).pos] with n h1
    rw [div_le_iff₀ h1,one_mul]
    exact P_anti _ (by linarith)

theorem residual_ratio (ha : small a) (hm : moderate a)
    (hx : Tendsto (fun n => b n/k a n) atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, 2*P n (b n) = a n)
    (z : ℕ → ℝ) (hz : ∀ n, |z n| ≤ 2) :
    Tendsto (fun n => P (n-2) (b n+z n)/a n) atTop (𝓝 (1/2)) := by
  have h1 := (shifted_P ha hm hx 4 (by norm_num)).div_const 2
  have h2 := (shifted_P ha hm (b:=fun n => b n+(-4)) (shift_scaled ha hx (-4)) 4
    (by norm_num)).inv₀ one_ne_zero
  simp only [inv_div,inv_one,add_assoc,neg_add_cancel,add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 (h2.div_const 2)
  · filter_upwards [h,ha.1,eventually_ge_atTop 2] with n he hp hn
    have hl := (P_anti n (show b n+z n+2 ≤ b n+4 by linarith [(abs_le.mp (hz n)).2])).trans
      (P_bounds hn (b n+z n)).1
    rw [div_div,mul_comm _ (2:ℝ),he]
    exact div_le_div_of_nonneg_right hl hp.1.le
  · filter_upwards [h,ha.1,eventually_ge_atTop 2] with n he hp hn
    have hl := (P_bounds hn (b n+z n)).2.trans
      (P_anti n (show b n+(-4) ≤ b n+z n-2 by linarith [(abs_le.mp (hz n)).1]))
    rw [div_div,mul_comm _ (2:ℝ),he]
    exact div_le_div_of_nonneg_right hl hp.1.le


theorem curvature_seq (ha : small a) (hm : moderate a)
    (h : ∀ᶠ n in atTop, 0 < b n ∧ 2*P n (b n) = a n)
    (z : ℕ → ℝ) (hz : ∀ n, |z n| ≤ 2) :
    Tendsto (fun n : ℕ => (n:ℝ)*ddP (n-2) (b n+z n)/entropyScale (a n)) atTop (𝓝 3) := by
  have hx := at_quantile ha hm h
  let x n := b n+z n
  have hy : Tendsto (fun n => x n/k a n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift_scaled ha hx (-2)) (shift_scaled ha hx 2)
    · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
        (add_le_add le_rfl (abs_le.mp (hz n)).1) (Real.sqrt_nonneg _)
    · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
        (add_le_add le_rfl (abs_le.mp (hz n)).2) (Real.sqrt_nonneg _)
  let G1 (n : ℕ) (x : ℝ) := -dP (n-2) x
  have h1 : ∀ᶠ n in atTop, LC (P (n-2)) ∧ ∀ y, HasDerivAt (P (n-2)) (-(G1 n y)) y := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact ⟨P_lc _,fun y => by unfold G1;rw [neg_neg];exact P_deriv (by omega) _⟩
  have hr : Rates a (fun n => P (n-2)) := residual_rates ha hm
  have hl := slope_limit ha hr h1 zero_lt_one hy
  have hs : Rates a (fun n y => G1 n y / w a n) := rate_derivative ha hr h1
  let G2 (n : ℕ) (x : ℝ) := ddP (n-2) x / w a n
  have h2 : ∀ᶠ n in atTop, LC (fun y => G1 n y / w a n) ∧
      ∀ y, HasDerivAt (fun t => G1 n t / w a n) (-(G2 n y)) y := by
    filter_upwards [eventually_ge_atTop 5,(ell_top ha).eventually (eventually_gt_atTop 0),
      (k_top ha).eventually (eventually_gt_atTop 0)] with n hn he hk
    have hw : 0 < w a n := div_pos he hk
    constructor
    · have heq : (fun y => G1 n y / w a n) = fun y => density (n-2) y / (2*w a n) := by
        ext y
        unfold G1 density
        field_simp
      rw [heq]
      exact (density_lc _).scale (by positivity)
    intro y
    unfold G2
    rw [← neg_div]
    exact (dP_deriv (by omega : 3 ≤ n-2) y).neg.div_const _
  have ht := slope_limit ha hs h2 zero_lt_one hy
  have hh := (((hl.mul ht).mul (residual_ratio ha hm hx (h.mono fun _ hn => hn.2) z hz)).const_mul (3/2))
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [(hr zero_lt_one hy).pos,(hs zero_lt_one hy).pos,
    (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_gt_atTop 0),
    ha.1,eventually_gt_atTop 0] with n hp hd he hk ha' hn
  have hw : 0 < w a n := div_pos he hk
  have hd' : 0 < G1 n (x n) := by
    have hpos : 0 < G1 n (x n)/w a n := hd
    rwa [lt_div_iff₀ hw,zero_mul] at hpos
  have hwe := w_eq hn he
  change 3/2 * (G1 n (x n) / P (n-2) (x n) / w a n *
    (ddP (n-2) (x n)/w a n/(G1 n (x n)/w a n)/w a n) * (P (n-2) (x n) / a n)) =
    n * ddP (n-2) (x n) / (a n * ell a n)
  have ha0 := ha'.1
  calc
    _ = 3/2 * ddP (n-2) (x n) / (a n * w a n^2) := by field_simp
    _ = _ := by rw [hwe]; field_simp

/-- Uniform asymptotic for the density derivative on the whole two-coordinate
window. Both the small shifts and the omitted coordinates are retained. -/
theorem curvature : Curvature := by
  intro a t ha hm ht ε hε
  let b := fun n : ℕ => t n * Real.sqrt n
  have h : ∀ᶠ n in atTop, 0 < b n ∧ 2 * P n (b n) = a n := by
    filter_upwards [ht,eventually_gt_atTop 0] with n hn hd
    exact ⟨mul_pos hn.1 (by positivity),hn.2⟩
  let S (n : ℕ) (z : ℝ) := |n * ddP (n-2) (b n+z) / entropyScale (a n) - 3| ≤ ε
  have hex (n : ℕ) : ∃ z : ℝ, |z| ≤ 2 ∧ (S n z → ∀ y, |y| ≤ 2 → S n y) := by
    by_cases hh : ∀ y, |y| ≤ 2 → S n y
    · exact ⟨0,by norm_num,fun _ => hh⟩
    push Not at hh
    obtain ⟨z,hz,hz'⟩ := hh
    exact ⟨z,hz,fun h => (hz' h).elim⟩
  choose z hz he using hex
  filter_upwards [Metric.tendsto_nhds.mp (curvature_seq ha hm h z hz) ε hε] with n hn
  rw [Real.dist_eq] at hn
  exact he n hn.le

end Diagonal.Transition.CapOrder
