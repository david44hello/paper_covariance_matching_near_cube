-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingTrim
public import Diagonal.CapOrderModerate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)

namespace Entries
open CapOrder

theorem weight (a : ℝ) :
    CapOrder.L (fun x y => W x * W y * a) = (16/9) * a := by
  have h : ∫ y, W y ∂CapOrder.J = (4:ℝ)/3 := by
    rw [CapOrder.J,I,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by norm_num : (-1:ℝ) ≤ 1)]
    unfold W
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun y : ℝ => y^2)).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  unfold CapOrder.L
  simp_rw [integral_mul_const,integral_const_mul,h,integral_mul_const,h]
  ring

def dEntry (n : ℕ) (s : ℝ) := CapOrder.D (n-2) (s * Real.sqrt n)
def bEntry (n : ℕ) (s : ℝ) := B (n-2) (s * Real.sqrt n)

theorem b_est {s p ε : ℝ} (h : CapOrder.Good n p s)
    (hc : ∀ z : ℝ, |z| ≤ 2 →
      |n * ddP (n-2) (s * Real.sqrt n + z) / entropyScale p - 3| ≤ ε) :
    |n * bEntry n s / entropyScale p - 2| ≤ 2/3*ε := by
  have hn := h.dim
  have hl := ddP_cont (show 3 ≤ n-2 by omega)
  let b := s * Real.sqrt n
  let g (x y : ℝ) := (n:ℝ) * ddP (n-2) (b-x-y) / entropyScale p
  have hg : Continuous (Function.uncurry (fun x y => W x * W y * g x y)) := by
    unfold Function.uncurry W g; fun_prop
  have he : n * bEntry n s / entropyScale p =
      3 * CapOrder.L (fun x y => W x * W y * g x y) / 8 := by
    unfold bEntry B CapOrder.L g b
    have hu (x y : ℝ) : W x * W y * ((n:ℝ) * ddP (n-2) (s * Real.sqrt n-x-y) / entropyScale p)
        = (4*n/(3*entropyScale p)) * (3*W x*W y * ddP (n-2) (s * Real.sqrt n-x-y)/4) := by ring
    simp_rw [hu,integral_const_mul]
    ring
  have hw {x : ℝ} (hx : x ∈ I) : 0 ≤ W x := by
    unfold W; nlinarith [hx.1,hx.2]
  have hb (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      W x * W y * (3-ε) ≤ W x * W y * g x y ∧ W x * W y * g x y ≤ W x * W y * (3+ε) := by
    have hz := hc (-x-y) (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    rw [← show b = s * Real.sqrt n by rfl, show b + (-x-y) = b-x-y by ring, abs_le] at hz
    unfold g
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hw hx) (hw hy)),
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hw hx) (hw hy))⟩
  have h1 := CapOrder.average (g:=fun x y => W x * W y * (3-ε))
    (by unfold Function.uncurry W; fun_prop) hg (fun x hx y hy =>
      add_le_add (hb x hx y hy).1 (hb y hy x hx).1)
  have h2 := CapOrder.average (h:=fun x y => W x * W y * (3+ε)) hg
    (by unfold Function.uncurry W; fun_prop) (fun x hx y hy =>
      add_le_add (hb x hx y hy).2 (hb y hy x hx).2)
  rw [weight] at h1 h2
  rw [he,abs_le]
  constructor <;> linarith

variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

theorem b_limit (hc : Curvature) (ha : Transition.small a) (h : TwoCapFamily a t A f)
    (hm : moderate a) :
    Tendsto (fun n => n * bEntry n (t n) / entropyScale (a n)) atTop (𝓝 2) := by
  have ht : ∀ᶠ n in atTop, 0 < t n ∧ 2 * P n (t n * Real.sqrt n) = a n := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn hd
    exact ⟨hn.1,(tail_eq hd hn.1).symm.trans hn.2.1⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hc ha hm ht ε hε,good ha h] with n hz hg
  rw [Real.dist_eq]
  exact (b_est hg hz).trans_lt (by linarith)

def q (a t : ℕ → ℝ) (n : ℕ) := bEntry n (t n) / (1-a n)
def r (a t : ℕ → ℝ) (n : ℕ) := (bEntry n (t n) - dEntry n (t n)) / (1-a n)

theorem eq_gram (ha : Transition.small a) (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, ∀ i j, M n (t n) i j =
      (1+r a t n) * (1 : Sq n) i j - q a t n := by
  filter_upwards [good ha h] with n hn
  intro i j
  have hh := pair_formula hn.dim hn.level hn.mass i j
  have hp : 0 < 1-a n := by linarith [hn.small]
  rw [Matrix.sub_apply,Matrix.one_apply] at hh
  rw [Matrix.one_apply,r,q,dEntry,bEntry]
  by_cases hij : i = j <;> simp only [hij,↓reduceIte] at * <;> field_simp <;> linarith

theorem rates {b : ℝ} (hc : Curvature) (ha : Transition.small a) (hb : 0 < b)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b))
    (h : TwoCapFamily a t A f) :
    Tendsto (fun n : ℕ => (n:ℝ) * r a t n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * ((n:ℝ) * q a t n)) atTop (𝓝 (2*b)) := by
  have hm : moderate a := TransitionRatio.tendsto_log_inv_div_nat
    (ha.1.mono fun _ h => h.1) ha.2 hb hs
  have hB := b_limit hc ha h hm
  have hD : Tendsto (fun n => n * dEntry n (t n) / entropyScale (a n)) atTop (𝓝 (4/5)) := by
    refine (trace_limit hc ha h hm).congr' ?_
    filter_upwards [good ha h] with n hn
    rw [T_eq hn.dim hn.level hn.mass]
    rfl
  have he : ∀ᶠ n in atTop, entropyScale (a n) ≠ 0 := by
    filter_upwards [ha.1] with n hn
    exact (mul_pos hn.1 (Real.log_pos ((one_lt_div hn.1).mpr hn.2))).ne'
  have hd := ha.2.const_sub 1
  rw [sub_zero] at hd
  constructor
  · have hh := ((hB.sub hD).mul (entropy_zero ha)).div hd one_ne_zero
    rw [mul_zero,zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [he] with n hn
    simp only [Pi.div_apply]
    rw [← sub_div,div_mul_cancel₀ _ hn,r]
    ring
  · have hh := (hB.mul hs).div hd one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [he] with n hn
    simp only [Pi.div_apply]
    rw [show scale n (a n) = Real.sqrt n * entropyScale (a n) by unfold scale entropyScale; ring,
      mul_comm (Real.sqrt n) (entropyScale _),← mul_assoc,div_mul_cancel₀ _ hn,q]
    ring

end Entries

end Diagonal.Transition.Crossing
