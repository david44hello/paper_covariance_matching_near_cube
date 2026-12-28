-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingSpectrum
public import Diagonal.CapOrderRate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder

/-! Leading second moment of the deleted caps. At the transition scale
a logarithmic moderate-deviation estimate suffices, even without bounds
on the derivatives of the projection density. -/

theorem scalar_majorant {L c : ℝ} (hl : 1 ≤ L) (_hc : 1 ≤ c) (hc' : c ≤ 2)
    (x : ℝ) :
    2*L*x^2 ≤ 2*L*c^2 + 8 * Real.exp (-(2*L*c)) *
      (Real.exp (2*L*x) + Real.exp (-(2*L*x))) := by
  have hl' : 0 ≤ L := by linarith
  rcases le_total |x| c with hh|hh
  · have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
  let y := L*(|x|-c)
  have hy : 0 ≤ y := mul_nonneg hl' (sub_nonneg.mpr hh)
  have ht : y^2 ≤ Real.exp (2*y) := by
    rw [two_mul y,Real.exp_add,← sq]
    exact pow_le_pow_left₀ hy (by linarith [Real.add_one_le_exp y]) 2
  have hu : Real.exp (2*y) ≤ Real.exp (-(2*L*c)) *
      (Real.exp (2*L*x) + Real.exp (-(2*L*x))) := by
    rw [show 2*y = -(2*L*c) + 2*L*|x| by unfold y; ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h,mul_neg]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hn : L*(|x|-c)^2 ≤ y^2 := by
    unfold y; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have he : 2*L*x^2 = 2*L*c^2 + 4*c*y + 2*(L*(|x|-c)^2) := by
    unfold y
    rw [← sq_abs x]; ring
  linarith only [he, mul_le_mul_of_nonneg_right hc' hy, hn, ht, Real.add_one_le_exp (2*y),
    Real.exp_pos (2*y),hu]

theorem cap_upper {p t L c : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hp : CapOrder.tail n t = p) (hl : 1 ≤ L) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (z : ℝ) (hz : z^2 = 6*L/n)
    (hm : Real.exp (-(2*L*c)) * mg n z ≤ p) :
    R n t ≤ 2 * L * c^2 * p + 16 * p := by
  let F (x : V n) := z * ∑ i, x i
  let E (x : V n) := Real.exp (F x) * cube n x
  let G (x : V n) := Real.exp (-F x) * cube n x
  let d := 8 * Real.exp (-(2*L*c))
  let K := (twoCaps n t)ᶜ
  have hL : 0 < L := by linarith
  have hF (x : V n) : 2*L*(F x/(2*L))^2 = 3*diagProj x^2 := by
    unfold F diagProj
    rw [div_pow,mul_pow z,hz,div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    ring
  have bound (x : V n) : cube n x * (3*diagProj x^2-1) ≤
      2*L*c^2 * cube n x + d * (E x + G x) := by
    have hh := scalar_majorant hl hc hc' (F x/(2*L))
    rw [hF,mul_div_cancel₀ _ (by positivity : 2*L ≠ 0)] at hh
    unfold E G d
    linarith only [(cube_isLaw n).nonneg x,
      mul_le_mul_of_nonneg_right hh ((cube_isLaw _).nonneg x)]
  have hi : Integrable E := mg_int n z
  have hj : Integrable G := Match.cube_product_int (by unfold F; fun_prop)
  have h1 := (cube_isLaw n).integrable.const_mul (2*L*c^2)
  have h2 : Integrable (fun x => d * (E x + G x)) := (hi.add hj).const_mul d
  have hh : R n t ≤ ∫ x in K, 2*L*c^2 * cube n x + d * (E x + G x) :=
    integral_mono (Envelope.cube_test
      (g := fun x : V n => 3*diagProj x^2-1) (by unfold diagProj; fun_prop)).integrableOn
      (h1.add h2).integrableOn bound
  have hneg : ∫ x, G x = mg n z := by
    have he (x : V n) : E (-x) = G x := by
      have hc : cube n (-x) = cube n x := by
        have hm : -x ∈ Q n ↔ x ∈ Q n := by simp [Q]
        by_cases hx : x ∈ Q n
        · simp [cube,uniform,hx,hm.mpr hx]
        · simp [cube,uniform,hx,mt hm.mp hx]
      simp [E,G,F,hc,Finset.sum_neg_distrib]
    simp_rw [← he]
    exact integral_neg_eq_self E volume
  rw [integral_add h1.integrableOn h2.integrableOn,integral_const_mul,integral_const_mul,
    show (∫ x in K, cube n x) = p from (mass_cut ht).trans hp,
    integral_add hi.integrableOn hj.integrableOn] at hh
  have he : (∫ x in K, E x) ≤ mg n z := setIntegral_le_integral hi
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x))
  have hg : (∫ x in K, G x) ≤ mg n z := (setIntegral_le_integral hj
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x))).trans_eq hneg
  unfold d at hh
  linarith only [hh,hm,mul_le_mul_of_nonneg_left (add_le_add he hg) (Real.exp_pos (-(2*L*c))).le]

variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

theorem self_rate (ha : Transition.small a) : Rate a a (-1) := by
  refine ⟨ha.1.mono fun _ h => h.1, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(ell_top ha).eventually (eventually_gt_atTop 0)] with n hn
  rw [eq_div_iff hn.ne',ell,one_div,Real.log_inv]
  ring

theorem lower_R (ha : Transition.small a) (hm : moderate a) (h : TwoCapFamily a t A f)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ n in atTop, 2*c^2 - 1 / ell a n ≤ R n (t n) / entropyScale (a n) := by
  have hl := Rate.lt ha (self_rate ha) (large_rate ha hm hc (scaled ha c)) (by nlinarith)
  filter_upwards [hl,ha.1,h,eventually_gt_atTop 0,
    (ell_top ha).eventually (eventually_gt_atTop 0)] with n hl' hn h' hd he
  have hq : c * CapOrder.k a n ≤ t n * Real.sqrt n := by
    have hh := (tail_eq hd h'.1).symm.trans h'.2.1
    by_contra! ht
    linarith only [hn.1,hh,hl',P_anti n ht.le]
  have hh := pow_le_pow_left₀ (by unfold CapOrder.k; positivity : 0 ≤ c * CapOrder.k a n) hq 2
  rw [mul_pow,CapOrder.k,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at hh
  have hk : 2*c^2*ell a n ≤ 3*t n ^ 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
    linarith only [hh]
  change _ ≤ _ / (a n * ell a n)
  rw [le_div_iff₀ (mul_pos hn.1 he)]
  refine le_trans ?_ (projection_lower h'.1 h'.2.1)
  rw [mul_comm (a n), ← mul_assoc, sub_mul, one_div,inv_mul_cancel₀ he.ne',mul_comm (a n)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub hk le_rfl) hn.1.le

theorem upper_R (ha : Transition.small a) (hm : moderate a) (h : TwoCapFamily a t A f)
    {c : ℝ} (hc : 1 < c) (hc' : c ≤ 2) :
    ∀ᶠ n in atTop, R n (t n) / entropyScale (a n) ≤ 2*c^2 + 16 / ell a n := by
  have hr := Rate.lt ha ((tilt_exp (-1) (scaled ha c) ha).mul (tilt_rate ha hm zero_lt_one))
    (self_rate ha) (by linarith)
  filter_upwards [hr,ha.1,h,eventually_gt_atTop 0,
    (ell_top ha).eventually (eventually_gt_atTop 1),
    (k_top ha).eventually (eventually_gt_atTop 0)] with n hr' hn h' hd he hk
  have he' : 0 < ell a n := by linarith
  have hz : (tilt a 1 n)^2 = 6 * ell a n / n := by
    rw [tilt,mul_pow,w_eq hd he']
    ring
  have hex : tilt a (-1) n * (c * CapOrder.k a n) = -(2 * ell a n * c) := by
    unfold tilt w
    field_simp

  rw [hex] at hr'
  have hh := cap_upper hd h'.1 h'.2.1 he.le hc.le hc' _ hz hr'.le
  change R _ _ / (a n * ell a n) ≤ _
  rw [div_le_iff₀ (mul_pos hn.1 he')]
  refine hh.trans_eq ?_
  field_simp

theorem R_limit (ha : Transition.small a) (hm : moderate a) (h : TwoCapFamily a t A f) :
    Tendsto (fun n => R n (t n) / entropyScale (a n)) atTop (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ht : Tendsto (fun c : ℝ => 2*c^2) (𝓝[<] 1) (𝓝 2) := by
      simpa using ((show Continuous (fun c : ℝ => 2*c^2) by fun_prop).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
    obtain ⟨c,hc,hc',he⟩ := ((show ∀ᶠ c in 𝓝[<] (1:ℝ), c < 1 from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (ht.eventually_const_lt hb))).exists
    have hl := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (ell_top ha)).const_sub (2*c^2)
    rw [sub_zero] at hl
    filter_upwards [lower_R ha hm h hc' hc,hl.eventually_const_lt he] with n hn h' using h'.trans_le hn
  · intro b hb
    have ht : Tendsto (fun c : ℝ => 2*c^2) (𝓝[>] 1) (𝓝 2) := by
      simpa using ((show Continuous (fun c : ℝ => 2*c^2) by fun_prop).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
    obtain ⟨c,hc,hc',he⟩ := ((show ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (1:ℝ)<2 by norm_num))).and
      (ht.eventually_lt_const hb))).exists
    have hu := ((tendsto_const_nhds (x := (16:ℝ))).div_atTop (ell_top ha)).const_add (2*c^2)
    rw [add_zero] at hu
    filter_upwards [upper_R ha hm h hc hc'.le,hu.eventually_lt_const he] with n hn h' using hn.trans_lt h'

end Diagonal.Transition.Crossing
