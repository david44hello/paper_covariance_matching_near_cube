-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiagonalTail
public import Diagonal.PriceTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Tilt
open Linear

def avg (g : ℝ → ℝ) := ∫ x, g x * box x

variable {g h : ℝ → ℝ}

theorem box_nn (x : ℝ) : 0 ≤ box x :=
  indicator_nonneg (fun _ _ => by norm_num) _

theorem box_int (hg : Continuous g) : Integrable (fun x => g x * box x) := by
  have he : (fun x => g x * box x) = (Icc (-1:ℝ) 1).indicator (fun x => g x * (1/2)) := by
    ext x
    simp [box, indicator, mul_ite]
  rw [he]
  exact ((hg.mul continuous_const).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem avg_mono (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x : ℝ, |x| ≤ 1 → g x ≤ h x) : avg g ≤ avg h := by
  refine integral_mono (box_int hg) (box_int hh) fun x => ?_
  by_cases hx : |x| ≤ 1
  · exact mul_le_mul_of_nonneg_right (he x hx) (box_nn _)
  · have h' : x ∉ Icc (-1:ℝ) 1 := fun h => hx (abs_le.mpr h)
    simp [box, h']

theorem avg_const (r : ℝ) : avg (fun _ => r) = r := by
  have h : (∫ x, box x) = 1 := by simpa using box_one
  rw [avg,integral_const_mul,h,mul_one]

theorem avg_mul (a : ℝ) (g : ℝ → ℝ) :
    avg (fun x => a * g x) = a * avg g := by
  simp only [avg,mul_assoc,integral_const_mul]

theorem avg_add (hg : Continuous g) (hh : Continuous h) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg,add_mul,integral_add (box_int hg) (box_int hh)]

theorem avg_sub (hg : Continuous g) (hh : Continuous h) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp only [avg,sub_mul,integral_sub (box_int hg) (box_int hh)]

theorem avg_odd (hg : ∀ x, g (-x) = -g x) : avg g = 0 := by
  have h := integral_neg_eq_self (fun y => g y * box y) volume
  have hb (x) : box (-x) = box x := by simp [box,indicator,and_comm,neg_le]
  simp only [hb,hg,neg_mul,integral_neg] at h
  unfold avg
  linarith

/-- A bounded coordinate test orthogonal to constants and the coordinate.
This condition is preserved by multiplication by a sign. -/
structure Residual (g : ℝ → ℝ) : Prop where
  continuous : Continuous g
  bound : ∀ x : ℝ, |x| ≤ 1 → |g x| ≤ 2
  centered : avg g = 0
  orthogonal : avg (fun x => x * g x) = 0

theorem local_exp {t z x y : ℝ} (ht : |t| ≤ 1) (hz : |z| ≤ 1/2)
    (hx : |x| ≤ 1) (hy : |y| ≤ 2) :
    Real.exp (t*x + z*y) ≤ Real.exp (t*x) + (z*y + z*t*(x*y)) + (t^4 + 16*z^2) := by
  have h1 : |t*x| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h2 : |z*y| ≤ |z| * 2 := by rw [abs_mul]; gcongr
  have hr := Real.abs_exp_sub_one_sub_id_le (h1.trans ht)
  have hs := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (show |z*y| ≤ 1 by linarith))
  have he := (Real.exp_le_exp.mpr ((le_abs_self _).trans (h1.trans ht))).trans Real.exp_one_lt_three.le
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs,sq_abs] at h3
  rw [sq_abs,mul_pow |z|,sq_abs] at h4
  have h5 : (Real.exp (t*x)-1-t*x)*(z*y) ≤ t^2 * (|z| * 2) := (le_abs_self ((Real.exp (t*x)-1-t*x)*(z*y))).trans (by
    rw [abs_mul]; exact mul_le_mul (hr.trans h3) h2 (abs_nonneg _) (sq_nonneg _))
  rw [Real.exp_add]
  linarith only [h5,mul_le_mul_of_nonneg_left (hs.trans h4) (Real.exp_nonneg (t*x)),
    mul_le_mul_of_nonneg_right he (sq_nonneg z),sq_nonneg (t^2-|z|),sq_abs z,sq_nonneg z]

theorem Residual.mgf (hg : Residual g) (t z : ℝ) :
    avg (fun x => Real.exp (t*x + z*g x)) ≤ Real.exp (t^2/6 + (t^4 + 16*z^2)) := by
  have hgc := hg.continuous
  have hi : Continuous (fun x => Real.exp (t*x + z*g x)) := by fun_prop
  have ht : avg (fun x => Real.exp (t*x)) ≤ Real.exp (t^2/6) := sharp_box t
  let r := t^4 + 16*z^2
  have hr : 0 ≤ r := by unfold r; positivity
  rw [Real.exp_add]
  by_cases h : |t| ≤ 1 ∧ |z| ≤ 1/2
  · let a := fun x => Real.exp (t*x)
    let b := fun x => z*g x + z*t*(x*g x)
    have ha : Continuous a := by unfold a; fun_prop
    have hb : Continuous b := by unfold b; fun_prop
    have hb0 : avg b = 0 := by
      unfold b
      rw [avg_add (by fun_prop) (by fun_prop),avg_mul,avg_mul,hg.centered,hg.orthogonal]
      ring
    refine (avg_mono (h := fun x => a x + b x + r) hi ((ha.add hb).add continuous_const)
      (fun x hx => local_exp h.1 h.2 hx (hg.bound x hx))).trans ?_
    rw [avg_add (g := fun x => a x + b x) (ha.add hb) continuous_const,avg_add ha hb,hb0,add_zero,avg_const]
    have he : 1 ≤ Real.exp (t^2/6) := Real.one_le_exp (by positivity)
    change avg a + r ≤ Real.exp (t^2/6) * Real.exp r
    have ha' : avg a ≤ Real.exp (t^2/6) := ht
    linarith only [ha',mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) (Real.exp_nonneg (t^2/6)),
      mul_le_mul_of_nonneg_right he hr]
  have hlarge : |z| * 2 ≤ r := by
    unfold r
    rcases not_and_or.mp h with h|h
    · have hh : 1 ≤ t^2 := by nlinarith [sq_abs t, not_le.mp h]
      nlinarith [sq_abs z,sq_nonneg (|z|-1),sq_nonneg (t^2-1)]
    · nlinarith [sq_abs z,not_le.mp h,sq_nonneg (t^2)]
  refine (avg_mono (h := fun x => Real.exp r * Real.exp (t*x)) hi (by fun_prop) ?_).trans ?_
  · intro x hx
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hzy : z*g x ≤ r := (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hg.bound x hx) (abs_nonneg _)).trans hlarge)
    linarith
  rw [avg_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (Real.exp_nonneg _)

end Diagonal.Transition.Tilt
