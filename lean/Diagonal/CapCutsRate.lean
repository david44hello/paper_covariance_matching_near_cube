-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsMGF
public import Diagonal.CapOrderScalar

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open Diagonal.Transition.CapOrder (lap lap_bounds w k ell w_eq w_zero ell_top k_top
  Rate tilt scaled tilt_exp)
variable {a : ℕ → ℝ} {u v : ∀ n, V n} {c r : ℝ}

def plus (u : V n) (x : ℝ) := {y | x < form u y}
def prob (u : V n) (x : ℝ) := ∫ y in plus u x, cube n y

@[fun_prop] theorem form_cont (u : V n) : Continuous (form u) :=
  continuous_const.mul (dot_cont _)

theorem prob_def (u : V n) (x : ℝ) : prob u x = ∫ y in plus u x, cube n y := rfl

theorem plus_meas (u : V n) (x : ℝ) : MeasurableSet (plus u x) :=
  measurableSet_lt measurable_const (form_cont u).measurable

theorem gen_int (v : V n) (z : ℝ) :
    Integrable (fun x => Real.exp (z * form v x) * cube n x) :=
  Match.cube_product_int (by fun_prop)

theorem chernoff (v : V n) (b : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (z*b)*prob v b ≤ gen v z := by
  rw [prob_def, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=plus v b) (gen_int v z)
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le ((cube_isLaw _).nonneg _)))
  exact setIntegral_mono_on ((cube_isLaw n).integrable.const_mul _).integrableOn
    (gen_int _ _).integrableOn (plus_meas v _)
    (fun x hx => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hz)) ((cube_isLaw _).nonneg x))

theorem three_tilt (v : V n) (a b : ℝ) {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    gen v z ≤ Real.exp (u*a)*gen v (z-u) + Real.exp (-(u*b))*gen v (z+u) +
      Real.exp (z*b)*prob v a := by
  let E (q : ℝ) (x : V n) := Real.exp (q*form v x) * cube n x
  have hi : Integrable (fun x => Real.exp (u*a)*E (z-u) x + Real.exp (-(u*b))*E (z+u) x) :=
    ((gen_int v _).const_mul _).add ((gen_int v _).const_mul _)
  have hj := ((cube_isLaw n).integrable.indicator (plus_meas v a)).const_mul (Real.exp (z*b))
  rw [prob_def,← integral_indicator (plus_meas v a)]
  unfold gen
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((gen_int v _).const_mul _) ((gen_int v _).const_mul _),
    ← integral_add hi hj]
  apply integral_mono (gen_int v z) (hi.add hj)
  intro x
  let S := form v x
  have hx := (cube_isLaw n).nonneg x
  change Real.exp (z*S) * cube n x ≤
    Real.exp (u*a)*(Real.exp ((z-u)*S)*cube n x) + Real.exp (-(u*b))*(Real.exp ((z+u)*S)*cube n x)
    + Real.exp (z*b)*(plus v a).indicator (cube n) x
  rw [← mul_assoc,← mul_assoc (Real.exp (-(u*b))),← Real.exp_add,← Real.exp_add]
  by_cases h : a < S
  · rw [indicator_of_mem (show x ∈ plus v a from h)]
    rcases le_total S b with hb|hb
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hz)) hx)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hx)) (by positivity)
  rw [indicator_of_notMem (show x ∉ plus v a from h),mul_zero,add_zero]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hx) (by positivity)



variable {x : ℕ → ℝ}

theorem unit_rate (ha : Transition.small a) (hm : Transition.moderate a) (hu : Flat u)
    (hnorm : ∀ᶠ n in atTop, u n ⬝ᵥ u n = 1) (hc : 0 < c) :
    Rate a (fun n => gen (u n) (tilt a c n)) (c^2) := by
  simpa only [mul_one] using gen_rate ha hm hu hnorm hc

theorem tilt_lower (ha : Transition.small a) (hm : Transition.moderate a) (hu : Flat u)
    (hnorm : ∀ᶠ n in atTop, u n ⬝ᵥ u n = 1) (hc : 0 < c)
    (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∃ p, Rate a p ((c+d)^2+2*(-(c+d))*(c+2*d)) ∧ ∀ᶠ n in atTop, p n ≤ prob (u n) (x n) := by
  let y (n : ℕ) := (c+2*d)*k a n
  have hm1 := unit_rate ha hm hu hnorm hc
  have hm2 := unit_rate ha hm hu hnorm (show 0 < c+d by positivity)
  have hm3 := unit_rate ha hm hu hnorm (show 0 < c+2*d by positivity)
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
  have ht := three_tilt (u n) (x n) (y n)
    (show 0 ≤ tilt a (c+d) n by unfold tilt; positivity)
    (show 0 ≤ tilt a d n by unfold tilt; positivity)
  rw [show tilt a (c+d) n-tilt a d n = tilt a c n by unfold tilt;ring,
    show tilt a (c+d) n+tilt a d n = tilt a (c+2*d) n by unfold tilt;ring,
    show -(tilt a d n*y n) = tilt a (-d) n*y n by unfold tilt;ring] at ht
  rw [show tilt a (-(c+d)) n*y n = -(tilt a (c+d) n*y n) by unfold tilt;ring,
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ht,h1,h2]

theorem large_rate (ha : Transition.small a) (hm : Transition.moderate a) (hu : Flat u)
    (hnorm : ∀ᶠ n in atTop, u n ⬝ᵥ u n = 1) (hc : 0 < c)
    (hx : Tendsto (fun n => x n/k a n) atTop (𝓝 c)) :
    Rate a (fun n => prob (u n) (x n)) (-(c^2)) := by
  obtain ⟨p,hp,hl⟩ := tilt_lower ha hm hu hnorm hc hx zero_lt_one
  have hpos : ∀ᶠ n in atTop, 0 < prob (u n) (x n) := by
    filter_upwards [hp.pos,hl] with n h k using h.trans_le k
  refine ⟨hpos,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    let F (d : ℝ) := (c+d)^2+2*(-(c+d))*(c+2*d)
    have ht : Continuous F := by unfold F; fun_prop
    have hlt : b < F 0 := by unfold F; linarith
    have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    obtain ⟨d,h1,h2⟩ := (hd.and ((ht.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt hlt)).exists
    obtain ⟨q,hq,hlq⟩ := tilt_lower ha hm hu hnorm hc hx h1
    filter_upwards [hq.pos,hlq,hq.lim.eventually_const_lt h2,
      (ell_top ha).eventually (eventually_gt_atTop 0)] with n hn h he hel
    exact he.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hn h) hel.le)
  · intro b hb
    have h := ((unit_rate ha hm hu hnorm hc).lim).sub (tilt_exp c hx ha).lim
    filter_upwards [hpos,h.eventually_lt_const (show c^2-2*c*c < b by linarith),
      (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_gt_atTop 0)]
      with n hp' ht he hk
    have hu := Real.log_le_log (mul_pos (Real.exp_pos _) hp')
      (chernoff (u n) (x n) (show 0 ≤ tilt a c n by unfold tilt w; positivity))
    rw [Real.log_mul (Real.exp_pos _).ne' hp'.ne'] at hu
    refine lt_of_le_of_lt ?_ ht
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) he.le

end Diagonal.Envelope.Cuts
