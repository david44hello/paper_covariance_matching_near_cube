-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderRate
public import Diagonal.CapOrderScalar

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

variable {a x : ℕ → ℝ} {c : ℝ}

def Rates (a : ℕ → ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  ∀ {x : ℕ → ℝ} {c : ℝ}, 0 < c → Tendsto (fun n => x n / k a n) atTop (𝓝 c) →
    Rate a (fun n => g n (x n)) (-(c^2))

theorem secant {u v : ℕ → ℝ} {d : ℝ} {g : ℕ → ℝ → ℝ}
    (ha : small a) (hr : Rates a g) (hc : 0 < c) (hd : 0 < d)
    (hu : Tendsto (fun n => u n/k a n) atTop (𝓝 c))
    (hv : Tendsto (fun n => v n/k a n) atTop (𝓝 d)) (h : c < d) :
    Tendsto (fun n => -slope (fun t => Real.log (g n t)) (u n) (v n) / w a n)
      atTop (𝓝 (c+d)) := by
  have ht := ((hr hc hu).lim.sub (hr hd hv).lim).div (hv.sub hu) (by linarith)
  rw [show (-(c^2) - -(d^2))/(d-c) = c+d from (div_eq_iff (by linarith)).mpr (by ring)] at ht
  refine ht.congr' ?_
  filter_upwards [(ell_top ha).eventually (eventually_gt_atTop 0),
    (k_top ha).eventually (eventually_gt_atTop 0)] with n he hk
  simp only [Pi.div_apply]
  rw [slope_def_field,w,← sub_div,← sub_div]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring


theorem slope_limit {g h : ℕ → ℝ → ℝ} (ha : small a) (hr : Rates a g)
    (hg : ∀ᶠ n in atTop, LC (g n) ∧ ∀ y, HasDerivAt (g n) (-(h n y)) y)
    (hc : 0 < c) (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c)) :
    Tendsto (fun n => h n (x n) / g n (x n) / w a n) atTop (𝓝 (2*c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hsmall⟩ := exists_between (lt_min hc hε)
  obtain ⟨hl,he⟩ := lt_min_iff.mp hsmall
  have h1 := scaled ha (c-d)
  have h2 := scaled ha (c+d)
  have hm : 0 < c-d := by linarith
  have hp : 0 < c+d := by linarith
  have ht1 := secant (u:=fun n => (c-d)*k a n) ha hr hm hc h1 hx (by linarith)
  have ht2 := secant (v:=fun n => (c+d)*k a n) ha hr hc hp hx h2 (by linarith)
  filter_upwards [ht1.eventually_const_lt (show 2*c-ε < c-d+c by linarith),
    ht2.eventually_lt_const (show c+(c+d) < 2*c+ε by linarith),hg,
    (hr hm (x:=fun n => (c-d)*k a n) h1).pos, (hr hc hx).pos,
    (hr hp (x:=fun n => (c+d)*k a n) h2).pos, h1.eventually_lt hx (by linarith),
    hx.eventually_lt h2 (by linarith),(ell_top ha).eventually (eventually_gt_atTop 0),
    (k_top ha).eventually (eventually_gt_atTop 0)] with n hb hu hlc hx1 hx0 hx2 ho1 ho2 hell hk
  have hw : 0 < w a n := div_pos hell hk
  have hder := (hlc.2 (x n)).log hx0.ne'
  rw [neg_div] at hder
  have hL := hlc.1.le_slope_of_hasDerivAt (x:=(c-d)*k a n) (y:=x n) hx1 hx0
    ((div_lt_div_iff_of_pos_right hk).mp ho1) hder
  have hU := hlc.1.slope_le_of_hasDerivAt (x:=x n) (y:=(c+d)*k a n) hx0 hx2
    ((div_lt_div_iff_of_pos_right hk).mp ho2) hder
  have hL' := div_le_div_of_nonneg_right (neg_le_neg hL) hw.le
  have hU' := div_le_div_of_nonneg_right (neg_le_neg hU) hw.le
  rw [Real.dist_eq,abs_lt]
  simp only [neg_neg] at hL' hU'
  constructor <;> linarith only [hb,hu,hL',hU']

theorem LC.scale {f : ℝ → ℝ} (hf : LC f) {z : ℝ} (hz : 0 < z) :
    LC (fun x => f x / z) := by
  have hpos (x) : 0 < f x / z ↔ 0 < f x := by rw [lt_div_iff₀ hz,zero_mul]
  refine ⟨fun x hx y hy a b ha hb he => (hpos _).mpr
    (hf.1 ((hpos _).mp hx) ((hpos _).mp hy) ha hb he),?_⟩
  intro x hx y hy a b ha hb he
  have h1 := (hpos _).mp hx
  have h2 := (hpos _).mp hy
  have h3 : 0 < f (a • x + b • y) := hf.1 h1 h2 ha hb he
  have h4 := hf.2 h1 h2 ha hb he
  dsimp only
  rw [Real.log_div h1.ne' hz.ne',Real.log_div h2.ne' hz.ne',Real.log_div h3.ne' hz.ne']
  simp only [smul_eq_mul] at *
  linarith [congrArg (· * Real.log z) he]

theorem rate_derivative {g h : ℕ → ℝ → ℝ} (ha : small a) (hr : Rates a g)
    (hg : ∀ᶠ n in atTop, LC (g n) ∧ ∀ y, HasDerivAt (g n) (-(h n y)) y) :
    Rates a (fun n x => h n x / w a n) := by
  intro x c hc hx
  have hv := slope_limit ha hr hg hc hx
  have hp : 0 < 2*c := by positivity
  have hpos := hv.eventually_const_lt hp
  have h1 := hr hc hx
  have ht := (hv.log hp.ne').div_atTop (ell_top ha)
  have he : Rate a (fun n => h n (x n) / g n (x n) / w a n) 0 := ⟨hpos,ht⟩
  have hh := he.mul h1
  rw [zero_add] at hh
  have heq : ∀ᶠ n in atTop, h n (x n) / g n (x n) / w a n * g n (x n) =
      h n (x n) / w a n := by
    filter_upwards [h1.pos] with n hn
    rw [div_right_comm,div_mul_cancel₀ _ hn.ne']
  constructor
  · filter_upwards [heq,hh.pos] with n h h' using h ▸ h'
  refine hh.lim.congr' ?_
  filter_upwards [heq] with n h
  rw [h]

theorem P_step_bound (n : ℕ) (x : ℝ) :
    P n (x+1) ≤ P (n+1) x ∧ P (n+1) x ≤ P n (x-1) := by
  have hn := (cube_isLaw n).integrable
  have hmeas : Measurable (fun y => P n (x-y)) :=
    (P_anti n).measurable.comp (by fun_prop)
  have hi : Integrable (fun y => P n (x-y)) J := by
    have h1 : Integrable (fun _ => (1:ℝ)) J := continuous_const.integrableOn_Icc
    apply h1.mono' hmeas.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,P_eq,abs_of_nonneg (integral_nonneg (cube_isLaw n).nonneg)]
    exact (setIntegral_le_integral hn (Eventually.of_forall (cube_isLaw _).nonneg)).trans_eq
      (cube_isLaw _).mass
  have he (a : ℝ) : (∫ _y, a ∂J) = 2*a := by
    rw [J,I,setIntegral_const,smul_eq_mul,Real.volume_real_Icc]; norm_num
  rw [P_step,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    mul_comm _ (2:ℝ),mul_comm (P n (x-1)),← he,← he]
  constructor
  · exact setIntegral_mono_on continuous_const.integrableOn_Icc hi measurableSet_Icc
      fun y hy => P_anti _ (by linarith [hy.1])
  exact setIntegral_mono_on hi continuous_const.integrableOn_Icc measurableSet_Icc
    fun y hy => P_anti _ (by linarith [hy.2])

theorem P_bounds (hn : 2 ≤ n) (x : ℝ) :
    P n (x+2) ≤ P (n-2) x ∧ P (n-2) x ≤ P n (x-2) := by
  have hex : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨m,rfl⟩ := hex
  rw [Nat.add_sub_cancel]
  constructor
  · refine (P_step_bound _ _).2.trans ?_
    rw [show x+2-1 = x+1 by ring]
    simpa using (P_step_bound m (x+1)).2
  · refine le_trans ?_ (P_step_bound _ _).1
    rw [show x-2+1 = x-1 by ring]
    simpa using (P_step_bound m (x-1)).1

theorem shift_scaled (ha : small a) (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c))
    (b : ℝ) : Tendsto (fun n => (x n+b)/k a n) atTop (𝓝 c) := by
  simpa only [add_div,add_zero] using hx.add ((tendsto_const_nhds (x:=b)).div_atTop (k_top ha))

theorem residual_rates (ha : small a) (hm : moderate a) :
    Rates a (fun n => P (n-2)) := by
  intro x c hc hx
  have h1 := large_rate ha hm hc (x:=fun n => x n+2) (shift_scaled ha hx 2)
  have h2 := large_rate ha hm hc (x:=fun n => x n+(-2)) (shift_scaled ha hx (-2))
  have hp : ∀ᶠ n in atTop, 0 < P (n-2) (x n) := by
    filter_upwards [h1.pos,eventually_ge_atTop 2] with n hn h
    exact hn.trans_le (P_bounds h (x n)).1
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' h1.lim h2.lim ?_ ?_⟩
  · filter_upwards [h1.pos,eventually_ge_atTop 2,(ell_top ha).eventually (eventually_gt_atTop 0)]
      with n hn h he
    exact div_le_div_of_nonneg_right (Real.log_le_log hn (P_bounds h (x n)).1) he.le
  · filter_upwards [hp,eventually_ge_atTop 2,(ell_top ha).eventually (eventually_gt_atTop 0)]
      with n hn h he
    exact div_le_div_of_nonneg_right (Real.log_le_log hn (P_bounds h (x n)).2) he.le

end Diagonal.Transition.CapOrder
