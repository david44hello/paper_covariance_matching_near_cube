-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderLimit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

/-- Scalar estimate for the density derivative of the sum of n-2 uniform
coordinates. Here the sum is unscaled, and P is the one-sided upper tail. -/
def Curvature : Prop :=
  ∀ {a t : ℕ → ℝ}, small a → moderate a →
    (∀ᶠ n in atTop, 0 < t n ∧ 2 * P n (t n * Real.sqrt n) = a n) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 2 →
      |n * ddP (n-2) (t n * Real.sqrt n + z) / entropyScale (a n) - 3| ≤ ε

theorem W_integral : (∫ y, W y ^ 2 ∂J) = 16/15 := by
  have he : (fun y => W y^2) = fun y => (1:ℝ) - 2*y^2 + y^4 := by
    ext y; unfold W; ring
  rw [he,J,I,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1),intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun y : ℝ => 1-2*y^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun y : ℝ => y^4)).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous (fun y : ℝ => 2*y^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow,integral_pow]
  norm_num

theorem L_const (a : ℝ) : L (fun _ y => W y^2 * a) = 32/15 * a := by
  unfold L
  simp_rw [integral_mul_const, W_integral]
  rw [J,I,setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
  norm_num

theorem T_ratio_bound {s p ε : ℝ} (h : Good n p s)
    (hc : ∀ z : ℝ, |z| ≤ 2 →
      |n * ddP (n-2) (s * Real.sqrt n + z) / entropyScale p - 3| ≤ ε) :
    |T n s / entropyScale p - 4/5| ≤ 4/15*ε := by
  have hn := h.dim
  have hl := ddP_cont (show 3 ≤ n-2 by omega)
  let b := s * Real.sqrt n
  let g (x y : ℝ) := (n:ℝ) * ddP (n-2) (b-x-y) / entropyScale p
  have hg : Continuous (Function.uncurry (fun x y => W y^2 * g x y)) := by
    unfold Function.uncurry W g; fun_prop
  have he : T n s / entropyScale p =
      L (fun x y => W y^2 * g x y) / 8 := by
    rw [T_eq hn h.level h.mass,D]
    unfold L g b
    have hu (x y : ℝ) : W y^2 * ((n:ℝ) * ddP (n-2) (s * Real.sqrt n-x-y) / entropyScale p)
        = (4*n/entropyScale p) * (W y^2 * ddP (n-2) (s * Real.sqrt n-x-y)/4) := by ring
    simp_rw [hu,integral_const_mul]
    ring
  have hb (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      W y^2 * (3-ε) ≤ W y^2 * g x y ∧ W y^2 * g x y ≤ W y^2 * (3+ε) := by
    have hz := hc (-x-y) (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    rw [← show b = s * Real.sqrt n by rfl, show b + (-x-y) = b-x-y by ring, abs_le] at hz
    unfold g
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩
  have h1 := average (g:=fun _ y => W y^2*(3-ε))
    (by unfold Function.uncurry W; fun_prop) hg (fun x hx y hy =>
      add_le_add (hb x hx y hy).1 (hb y hy x hx).1)
  have h2 := average (h:=fun _ y => W y^2*(3+ε)) hg
    (by unfold Function.uncurry W; fun_prop) (fun x hx y hy =>
      add_le_add (hb x hx y hy).2 (hb y hy x hx).2)
  rw [L_const] at h1 h2
  rw [he,abs_le]
  constructor <;> linarith

variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

theorem trace_limit (hc : Curvature) (ha : small a) (h : TwoCapFamily a t A f) (hm : moderate a) :
    Tendsto (fun n => T n (t n) / entropyScale (a n)) atTop (𝓝 (4/5)) := by
  have ht : ∀ᶠ n in atTop, 0 < t n ∧ 2 * P n (t n * Real.sqrt n) = a n := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn hd
    exact ⟨hn.1,(tail_eq hd hn.1).symm.trans hn.2.1⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hc ha hm ht ε hε,good ha h] with n hz hg
  rw [Real.dist_eq]
  exact (T_ratio_bound hg hz).trans_lt (by linarith)

theorem expansion_limit (ha : small a) (h : TwoCapFamily a t A f) :
    Tendsto (fun n => G (f n) / entropyScale (a n) - T n (t n) / entropyScale (a n))
      atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop (CapScale.log_inv_atTop ha)
  have h2 := h1.add ((entropy_zero ha).const_mul (10^6))
  rw [mul_zero, add_zero] at h2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [good ha h,maps h,h2.eventually_lt_const hε] with n hg he hz
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ hz
  have hp := hg.pos
  have hlog : 0 < Real.log (1/a n) := Real.log_pos ((one_lt_div hp).mpr (by linarith [hg.small]))
  have hs : 0 < entropyScale (a n) := mul_pos hp hlog
  have ho : order n (a n) ≤ entropyScale (a n) := mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le
  rw [he.2, ← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,add_mul,
    show (4 / Real.log (1/a n)) * entropyScale (a n) = 4*a n by unfold entropyScale; field_simp]
  linarith only [hg.expansion,pow_le_pow_left₀ hg.nonneg.le ho 2]

theorem moderate_ratio (hc : Curvature) (ha : small a) (h : TwoCapFamily a t A f)
    (hm : moderate a) :
    ratio (fun n => G (f n)) (fun n => (4/5) * entropyScale (a n)) := by
  have hh := ((expansion_limit ha h).add (trace_limit hc ha h hm)).div_const (4/5)
  norm_num at hh
  exact hh.congr' (Eventually.of_forall fun n => by ring)

end Diagonal.Transition.CapOrder
