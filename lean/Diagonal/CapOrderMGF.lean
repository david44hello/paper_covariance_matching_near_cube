-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderModerate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Linear (box)
def lap (z : ℝ) := ∫ y, Real.exp (z*y)*box y

theorem lap_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z^2*(1/6-3*z) ≤ Real.log (lap z) ∧ Real.log (lap z) ≤ z^2*(1/6+3*z) := by
  let F (y : ℝ) := 1 + z*y + z^2/2*(y*y)
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun y => g y * box y) := by
    have he : (fun y => g y * box y) = (Icc (-1:ℝ) 1).indicator (fun y => g y * (1/2)) := by
      ext y
      simp [box, indicator, mul_ite]
    rw [he]
    exact ((hg.mul continuous_const).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have he : (∫ y, F y * box y) = 1+z^2/6 := by
    simp only [F,add_mul,mul_assoc z,mul_assoc (z^2/2)]
    have h0 := hi (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const)
    have h1 := hi (show Continuous (fun y : ℝ => y) from continuous_id)
    have h2 := hi (show Continuous (fun y : ℝ => y*y) by fun_prop)
    have h3 : Integrable (fun y => 1 * box y + z * (y * box y)) := h0.add (h1.const_mul _)
    rw [integral_add h3 (h2.const_mul _),integral_add h0 (h1.const_mul _),
      integral_const_mul z,integral_const_mul (z^2/2),Linear.box_one,Linear.box_id,Linear.box_sq]
    ring
  have h : |lap z - (1+z^2/6)| ≤ z^3 := by
    rw [lap,← he, ← integral_sub (hi (by fun_prop)) (hi (by unfold F;fun_prop))]
    apply (abs_integral_le_integral_abs).trans
    have h0 : (∫ y, z^3 * box y) = z^3 := by
      have hb := Linear.box_one
      simp only [one_mul] at hb
      rw [integral_const_mul,hb,mul_one]
    apply le_trans _ h0.le
    have hi' := (hi (show Continuous (fun y : ℝ => Real.exp (z*y)) by fun_prop)).sub
      (hi (show Continuous F by unfold F;fun_prop))
    apply integral_mono hi'.abs (hi continuous_const)
    intro y
    change |Real.exp (z*y)*box y - F y*box y| ≤ z^3*box y
    by_cases hy : |y| ≤ 1
    · have hyz : |z*y| ≤ z := by
        rw [abs_mul, abs_of_nonneg hz]; exact mul_le_of_le_one_right hz hy
      have h1 := Real.exp_bound (hyz.trans hz') (by norm_num : 0 < 3)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1
      have hb : 0 ≤ box y := indicator_nonneg (fun _ _ => by norm_num) _
      rw [← sub_mul,abs_mul,abs_of_nonneg hb]
      apply mul_le_mul_of_nonneg_right _ hb
      rw [abs_le] at h1 ⊢
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hyz 3
      rw [abs_mul] at h2
      unfold F
      constructor <;> linarith [pow_nonneg hz 3]
    · have hy' : y ∉ I := fun h => hy (abs_le.mpr h)
      simp [box,show y ∉ Icc (-1:ℝ) 1 from hy']
  rw [abs_le] at h
  have h0 : 1 ≤ lap z := (Linear.box_exp z).1
  have hp : 0 < lap z := by linarith
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp),by linarith [Real.log_le_sub_one_of_pos hp,pow_nonneg hz 3]⟩
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
  have h3 : lap z - 1 ≤ 2*z := by
    nlinarith [mul_le_mul_of_nonneg_left hz' (sq_nonneg z)]
  linarith only [h.1,mul_le_mul_of_nonneg_left h3 (sq_nonneg z),
    mul_le_mul_of_nonneg_left h0 (pow_nonneg hz 3),pow_nonneg hz 3]

def ell (a : ℕ → ℝ) (n : ℕ) := Real.log (1/a n)
def k (a : ℕ → ℝ) (n : ℕ) := Real.sqrt ((2/3) * ell a n * n)
def w (a : ℕ → ℝ) (n : ℕ) := ell a n / k a n
def mg (n : ℕ) (z : ℝ) := ∫ x : V n, Real.exp (z * ∑ i, x i) * cube n x

variable {a : ℕ → ℝ}

theorem ell_top (ha : small a) : Tendsto (ell a) atTop atTop := CapScale.log_inv_atTop ha
theorem k_top (ha : small a) : Tendsto (k a) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (((ell_top ha).const_mul_atTop (by norm_num : (0:ℝ)<2/3)).atTop_mul_atTop₀
    tendsto_natCast_atTop_atTop)

theorem w_eq (hn : 0 < n) (he : 0 < ell a n) :
    w a n ^ 2 = (3/2)*ell a n/n := by
  rw [w,k,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem w_zero (ha : small a) (hm : moderate a) : Tendsto (w a) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ell a n / n) atTop (𝓝 0) := hm
  have h := (ht.const_mul (3/2)).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,(ell_top ha).eventually (eventually_gt_atTop 0),
    (k_top ha).eventually (eventually_gt_atTop 0)] with n hn he hk
  rw [← mul_div_assoc, ← w_eq hn he,Real.sqrt_sq (show 0 ≤ w a n from div_nonneg he.le hk.le)]

theorem mg_eq (n : ℕ) (z : ℝ) : mg n z = lap z ^ n := by
  have h := Linear.box_eq (fun _ : Fin n => fun y => Real.exp (z*y))
  simpa only [← Real.exp_sum, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin,mg,lap] using h

theorem mg_pos (n : ℕ) (z : ℝ) : 0 < mg n z := by
  rw [mg_eq]
  exact pow_pos (zero_lt_one.trans_le (Linear.box_exp z).1) _

theorem mg_limit (ha : small a) (hm : moderate a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => Real.log (mg n (2*c*w a n)) / ell a n) atTop (𝓝 (c^2)) := by
  have hz := (w_zero ha hm).const_mul (2*c)
  rw [mul_zero] at hz
  have h : ∀ᶠ n in atTop, |Real.log (mg n (2*c*w a n)) / ell a n - c^2| ≤
      18*c^2*(2*c*w a n) := by
    filter_upwards [hz.eventually_le_const zero_lt_one,eventually_gt_atTop 0,
      (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_gt_atTop 0)]
      with n hs hn he hk
    let z := 2*c*w a n
    have h0 : 0 < z := mul_pos (by positivity) (div_pos he hk)
    have hl := lap_bounds h0.le hs
    have hz' : (n:ℝ)*z^2 = 6*c^2*ell a n := by
      rw [show z = 2*c*w a n from rfl, mul_pow,w_eq hn he]; field_simp; ring
    have hp : 0 < lap z := zero_lt_one.trans_le (Linear.box_exp z).1
    rw [mg_eq,Real.log_pow,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
      le_div_iff₀ he,div_le_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg (α:=ℝ) n)
    have h2 := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α:=ℝ) n)
    rw [← mul_assoc,hz'] at h1
    rw [← mul_assoc,hz'] at h2
    unfold z at *
    constructor <;> linarith only [h1,h2]
  have ht := hz.const_mul (18*c^2)
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h,ht.eventually_lt_const hε] with n h1 h2
  rw [Real.dist_eq]
  exact h1.trans_lt h2

end Diagonal.Transition.CapOrder
