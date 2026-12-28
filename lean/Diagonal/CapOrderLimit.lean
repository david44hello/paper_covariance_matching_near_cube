-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderBound

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

theorem slab (hn : 2 ≤ n) {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) :
    P n x - P n (x+r) ≤ r/x := by
  have hi := dP_cont hn
  have he (a b : ℝ) :
      (∫ t in a..b, dP n t) = P n b - P n a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => P_deriv hn t)
      (hi.intervalIntegrable _ _)
  have h1 : (∫ t in (0:ℝ)..x, dP n t) ≤ ∫ _t in (0:ℝ)..x, dP n x := by
    apply intervalIntegral.integral_mono_on hx.le (hi.intervalIntegrable _ _)
      intervalIntegrable_const
    exact fun t ht => dP_mono hn ht.1 hx.le ht.2
  have h2 : (∫ _t in x..(x+r), dP n x) ≤ ∫ t in x..(x+r), dP n t := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hi.intervalIntegrable _ _)
    exact fun t ht => dP_mono hn hx.le (hx.le.trans ht.1) ht.1
  rw [he, intervalIntegral.integral_const,smul_eq_mul] at h1
  rw [he, intervalIntegral.integral_const,smul_eq_mul] at h2
  have h0 : P n 0 ≤ 1 := by
    rw [P_eq]
    exact (setIntegral_le_integral (cube_isLaw n).integrable
      (Eventually.of_forall (cube_isLaw _).nonneg)).trans_eq (cube_isLaw n).mass
  have hp : 0 ≤ P n x := by rw [P_eq]; exact integral_nonneg (cube_isLaw _).nonneg
  rw [le_div_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right h2 hx.le,
    mul_le_mul_of_nonneg_right (show -1 ≤ x*dP n x by linarith) hr]

variable {p s C : ℝ}

theorem Good.distance (h : Good n p s) (hC : 0 < C) (hr : LocalRows C)
    (hc : 2*C*p < 1) :
    1 - 4*C/s ≤ d (raw n s) / p ∧ d (raw n s) / p ≤ 1 := by
  have hs := h.level
  have hp := h.pos
  have hn := h.dim
  have hn' : 0 < n := by omega
  have hx : 0 < Real.sqrt n := by positivity
  let : Nonempty (Frame n) := ⟨Envelope.identityFrame n⟩
  constructor
  · rw [le_div_iff₀ hp]
    apply le_ciInf
    intro A
    by_cases hA : tv (raw n s) (reference A) ≤ p
    · obtain ⟨Q',hq,hrow⟩ := hr hn' A
      have ht := (triangle hs h.mass A).trans (add_le_add le_rfl hA)
      have hmin : min 1 (Match.rows (mat Q'-1)) ≤ 2*C*p :=
        hrow.trans (by linarith [mul_le_mul_of_nonneg_left ht hC.le])
      have hm := (min_le_iff.mp hmin).resolve_left (not_le.mpr hc)
      have hb : 0 < s+2*C*p := by positivity
      have hv : tail n (s+2*C*p) ≤ tv (raw n s) (reference A) := by
        rw [← mass_cut hb, ← hq]
        apply Envelope.displaced_outside (caps_body n hs).1 (caps_body n hb).1
        intro x h1 h2
        refine ⟨h1,?_⟩
        have hh := (move hn' Q' x h1).trans hm
        have hu : |diagProj (Q' x)| ≤ s := h2.2
        change |diagProj x| ≤ s + 2*C*p
        rw [abs_le] at hh hu ⊢
        constructor <;> linarith
      have hv' := h.mass
      rw [tail_eq hn' hb,add_mul] at hv
      rw [tail_eq hn' hs] at hv'
      have hz := slab (n:=n) (by omega) (mul_pos hs hx)
        (show 0 ≤ 2*C*p*Real.sqrt n by positivity)
      rw [mul_div_mul_right _ _ hx.ne'] at hz
      simp only [div_eq_mul_inv] at hz ⊢
      linarith
    have h' : 0 ≤ 4*C/s := by positivity
    linarith [mul_nonneg h' hp.le]
  · rw [div_le_iff₀ hp,one_mul]
    simpa only [Envelope.identity_ref,tv_eq hs h.mass] using
      Match.d_le_reference (raw n s) (Envelope.identityFrame n)

variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

theorem depth_top (ha : small a) : Tendsto (fun n => depth n (a n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(CapScale.log_inv_atTop ha).eventually (eventually_ge_atTop b),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)] with n h1 h2
  exact le_min h2 h1

theorem entropy_zero (ha : small a) : Tendsto (fun n => entropyScale (a n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1/a n) atTop atTop := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
      (show Tendsto a atTop (𝓝[>] (0:ℝ)) from
        tendsto_nhdsWithin_iff.mpr ⟨ha.2,ha.1.mono fun _ h => h.1⟩)
  refine (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).congr' ?_
  exact Eventually.of_forall fun n => by simp [entropyScale, div_eq_mul_inv, mul_comm]

theorem order_zero (ha : small a) : Tendsto (fun n => order n (a n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (entropy_zero ha)
  · filter_upwards [ha.1,(depth_top ha).eventually (eventually_ge_atTop 0)] with n h1 h2
    exact mul_nonneg h1.1.le h2
  · exact ha.1.mono fun n h => mul_le_mul_of_nonneg_left (min_le_right _ _) h.1.le

theorem good (ha : small a) (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, Good n (a n) (t n) := by
  filter_upwards [eventually_ge_atTop 6,ha.1,ha.2.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    h, (depth_top ha).eventually (eventually_ge_atTop (10^6)),
    (order_zero ha).eventually_le_const (by norm_num : (0:ℝ) < 1/10^12)] with n hn hp hh ht hl hc
  exact ⟨hn,hp.1,hh,ht.1,ht.2.1,hl,hc⟩

theorem level_top (ha : small a) (h : TwoCapFamily a t A f) : Tendsto t atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [good ha h, (depth_top ha).eventually (eventually_ge_atTop (6400*b^2))]
    with n hg hl
  have h' := threshold_sq (lt_of_lt_of_le (by norm_num) hg.dim) hg.level hg.mass hg.pos
    (by linarith [hg.large])
  nlinarith [hg.level]

theorem maps (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, d (f n) = d (raw n (t n)) ∧ G (f n) = G (raw n (t n)) := by
  filter_upwards [h] with n hn
  rw [hn.2.2.2.2,linear_image_density,d_map,gap_frame (caps_body _ hn.1).1.isLaw]
  exact ⟨rfl,rfl⟩

theorem dist_ratio (hC : 0 < C) (hr : LocalRows C)
    (ha : small a) (h : TwoCapFamily a t A f) :
    ratio (fun n => d (f n)) a := by
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=4*C)).div_atTop (level_top ha h))
  rw [sub_zero] at hl
  have hx := ha.2.const_mul (2*C)
  rw [mul_zero] at hx
  have hb : ∀ᶠ n in atTop, 1 - 4*C/t n ≤ d (f n)/a n ∧ d (f n)/a n ≤ 1 := by
    filter_upwards [good ha h,maps h,hx.eventually_lt_const zero_lt_one] with n hg he hn
    rw [he.1]
    exact hg.distance hC hr hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hb.mono fun _ hn => hn.1) (hb.mono fun _ hn => hn.2)

theorem gap_order (ha : small a) (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, order n (a n)/20000 ≤ G (f n) ∧ G (f n) ≤ 55*order n (a n) := by
  filter_upwards [good ha h,maps h] with n hg he
  rw [he.2]
  exact hg.gap

theorem gap_zero (ha : small a) (h : TwoCapFamily a t A f) :
    Tendsto (fun n => G (f n)) atTop (𝓝 0) := by
  have h1 := (order_zero ha).div_const 20000
  have h2 := (order_zero ha).const_mul 55
  rw [zero_div] at h1
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    ((gap_order ha h).mono fun _ hn => hn.1) ((gap_order ha h).mono fun _ hn => hn.2)

end Diagonal.Transition.CapOrder
