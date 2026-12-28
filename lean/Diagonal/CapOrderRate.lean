-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderMGF

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

theorem mg_int (n : ℕ) (z : ℝ) :
    Integrable (fun x : V n => Real.exp (z * ∑ i, x i) * cube n x) :=
  Match.cube_product_int (by fun_prop)

theorem chernoff (n : ℕ) (b : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (z*b)*P n b ≤ mg n z := by
  rw [P_eq, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=side b) (mg_int n z)
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le ((cube_isLaw _).nonneg _)))
  exact setIntegral_mono_on ((cube_isLaw n).integrable.const_mul _).integrableOn
    (mg_int _ _).integrableOn (side_meas _)
    (fun x hx => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hz)) ((cube_isLaw _).nonneg x))

theorem three_tilt (n : ℕ) (a b : ℝ) {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    mg n z ≤ Real.exp (u*a)*mg n (z-u) + Real.exp (-(u*b))*mg n (z+u) +
      Real.exp (z*b)*P n a := by
  let E (q : ℝ) (x : V n) := Real.exp (q*∑ i, x i) * cube n x
  have hi : Integrable (fun x => Real.exp (u*a)*E (z-u) x + Real.exp (-(u*b))*E (z+u) x) :=
    ((mg_int n _).const_mul _).add ((mg_int n _).const_mul _)
  have hj := ((cube_isLaw n).integrable.indicator (side_meas a)).const_mul (Real.exp (z*b))
  rw [P_eq,← integral_indicator (side_meas a)]
  unfold mg
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((mg_int n _).const_mul _) ((mg_int n _).const_mul _),
    ← integral_add hi hj]
  apply integral_mono (mg_int n z) (hi.add hj)
  intro x
  let S := ∑ i, x i
  have hx := (cube_isLaw n).nonneg x
  change Real.exp (z*S) * cube n x ≤
    Real.exp (u*a)*(Real.exp ((z-u)*S)*cube n x) + Real.exp (-(u*b))*(Real.exp ((z+u)*S)*cube n x)
    + Real.exp (z*b)*(side a).indicator (cube n) x
  rw [← mul_assoc,← mul_assoc (Real.exp (-(u*b))),← Real.exp_add,← Real.exp_add]
  by_cases h : a < S
  · rw [indicator_of_mem (show x ∈ side a from h)]
    rcases le_total S b with hb|hb
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hz)) hx)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hx)) (by positivity)
  rw [indicator_of_notMem (show x ∉ side a from h),mul_zero,add_zero]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hx) (by positivity)


variable {a x : ℕ → ℝ} {c : ℝ}

structure Rate (a p : ℕ → ℝ) (c : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < p n
  lim : Tendsto (fun n => Real.log (p n)/ell a n) atTop (𝓝 c)

theorem Rate.mul {p q : ℕ → ℝ} {d : ℝ} (hp : Rate a p c) (hq : Rate a q d) :
    Rate a (fun n => p n*q n) (c+d) := by
  constructor
  · filter_upwards [hp.pos,hq.pos] with n h k using mul_pos h k
  refine (hp.lim.add hq.lim).congr' ?_
  filter_upwards [hp.pos,hq.pos] with n h k
  rw [Real.log_mul h.ne' k.ne',add_div]

theorem Rate.shift {p : ℕ → ℝ} (ha : small a) (hp : Rate a p c) {d : ℝ} (hd : 0 < d) :
    Rate a (fun n => d * p n) c := by
  have he : Rate a (fun _ => d) 0 := ⟨Eventually.of_forall fun _ => hd,
    tendsto_const_nhds.div_atTop (ell_top ha)⟩
  simpa only [zero_add] using he.mul hp

theorem Rate.lt {p q : ℕ → ℝ} {d : ℝ} (ha : small a)
    (hp : Rate a p c) (hq : Rate a q d) (h : c < d) :
    ∀ᶠ n in atTop, p n < q n := by
  filter_upwards [hp.pos,hq.pos,(ell_top ha).eventually (eventually_gt_atTop 0),
    hp.lim.eventually_lt hq.lim h] with n h1 h2 hl he
  exact (Real.log_lt_log_iff h1 h2).mp ((div_lt_div_iff_of_pos_right hl).mp he)

def tilt (a : ℕ → ℝ) (c : ℝ) (n : ℕ) := 2*c*w a n

theorem tilt_rate (ha : small a) (hm : moderate a) (hc : 0 < c) :
    Rate a (fun n => mg n (tilt a c n)) (c^2) :=
  ⟨Eventually.of_forall fun _ => mg_pos _ _,mg_limit ha hm hc⟩

theorem tilt_exp (d : ℝ) (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c)) (ha : small a) :
    Rate a (fun n => Real.exp (tilt a d n*x n)) (2*d*c) := by
  refine ⟨Eventually.of_forall fun _ => Real.exp_pos _, (hx.const_mul (2*d)).congr' ?_⟩
  filter_upwards [(ell_top ha).eventually (eventually_gt_atTop 0)] with n hn
  rw [Real.log_exp,tilt,w]
  field_simp

theorem scaled (ha : small a) (c : ℝ) :
    Tendsto (fun n => c * k a n / k a n) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(k_top ha).eventually (eventually_gt_atTop 0)] with n hn
  rw [mul_div_cancel_right₀ _ hn.ne']

theorem tilt_lower (ha : small a) (hm : moderate a) (hc : 0 < c)
    (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∃ p, Rate a p ((c+d)^2+2*(-(c+d))*(c+2*d)) ∧ ∀ᶠ n in atTop, p n ≤ P n (x n) := by
  let y (n : ℕ) := (c+2*d)*k a n
  have hm1 := tilt_rate ha hm hc
  have hm2 := tilt_rate ha hm (show 0 < c+d by positivity)
  have hm3 := tilt_rate ha hm (show 0 < c+2*d by positivity)
  have hlo := (tilt_exp d hx ha).mul hm1
  have hhi := (tilt_exp (-d) (x:=y) (scaled ha _) ha).mul hm3
  have hmid := Rate.shift ha hm2 (by norm_num : (0:ℝ) < 1/4)
  have he := (Rate.shift ha hm2 (by norm_num : (0:ℝ) < 1/2)).mul
    (tilt_exp (-(c+d)) (x:=y) (scaled ha _) ha)
  refine ⟨_,he,?_⟩
  filter_upwards [Rate.lt ha hlo hmid (by nlinarith [sq_pos_of_pos hd]),
    Rate.lt ha hhi hmid (by nlinarith [sq_pos_of_pos hd]),
    (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_gt_atTop 0)]
    with n h1 h2 hl hk
  have hw : 0 < w a n := div_pos hl hk
  have ht := three_tilt n (x n) (y n)
    (show 0 ≤ tilt a (c+d) n by unfold tilt; positivity)
    (show 0 ≤ tilt a d n by unfold tilt; positivity)
  rw [show tilt a (c+d) n-tilt a d n = tilt a c n by unfold tilt;ring,
    show tilt a (c+d) n+tilt a d n = tilt a (c+2*d) n by unfold tilt;ring,
    show -(tilt a d n*y n) = tilt a (-d) n*y n by unfold tilt;ring] at ht
  rw [show tilt a (-(c+d)) n*y n = -(tilt a (c+d) n*y n) by unfold tilt;ring,
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ht,h1,h2]

theorem large_rate (ha : small a) (hm : moderate a) (hc : 0 < c)
    (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c)) :
    Rate a (fun n => P n (x n)) (-(c^2)) := by
  obtain ⟨p,hp,hl⟩ := tilt_lower ha hm hc hx zero_lt_one
  have hpos : ∀ᶠ n in atTop, 0 < P n (x n) := by
    filter_upwards [hp.pos,hl] with n h k using h.trans_le k
  refine ⟨hpos,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    let F (d : ℝ) := (c+d)^2+2*(-(c+d))*(c+2*d)
    have ht : Continuous F := by unfold F; fun_prop
    have hlt : b < F 0 := by unfold F; linarith
    have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    obtain ⟨d,h1,h2⟩ := (hd.and ((ht.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt hlt)).exists
    obtain ⟨q,hq,hlq⟩ := tilt_lower ha hm hc hx h1
    filter_upwards [hq.pos,hlq,hq.lim.eventually_const_lt h2,
      (ell_top ha).eventually (eventually_gt_atTop 0)] with n hn h he hel
    exact he.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hn h) hel.le)
  · intro b hb
    have h := (mg_limit ha hm hc).sub (tilt_exp c hx ha).lim
    filter_upwards [hpos,h.eventually_lt_const (show c^2-2*c*c < b by linarith),
      (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_gt_atTop 0)]
      with n hp' ht he hk
    have hu := Real.log_le_log (mul_pos (Real.exp_pos _) hp')
      (chernoff n (x n) (show 0 ≤ tilt a c n by unfold tilt w; positivity))
    rw [Real.log_mul (Real.exp_pos _).ne' hp'.ne'] at hu
    refine lt_of_le_of_lt ?_ ht
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by unfold tilt at *; linarith only [hu]) he.le

end Diagonal.Transition.CapOrder
