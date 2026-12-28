-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderBase
public import Diagonal.LinearProduct

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Diagonal.Linear (box)

private theorem box_int {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun y => g y * box y) := by
  have he : (fun y => g y * box y) = (Icc (-1:ℝ) 1).indicator (fun y => g y * (1/2)) := by
    ext y
    simp [box, indicator, mul_ite]
  rw [he]
  exact ((hg.mul continuous_const).integrableOn_Icc).integrable_indicator measurableSet_Icc

private theorem cosh_lo {z : ℝ} (hz : |z| ≤ 1) : 1 + z^2/6 ≤ Real.cosh z := by
  rw [← Real.cosh_abs, Real.cosh_eq, Real.exp_neg]
  have h := Real.add_one_le_exp |z|
  have hu := (Real.exp_le_exp.mpr hz).trans Real.exp_one_lt_three.le
  field_simp
  nlinarith [sq_abs z, pow_le_pow_left₀ (abs_nonneg z) (show |z| ≤ Real.exp |z| - 1 by linarith) 2,
    mul_le_mul_of_nonneg_right hu (sq_nonneg z)]

private theorem box_lo {u : ℝ} (hu : u^2 ≤ 1) :
    Real.exp (u^2/20) ≤ ∫ y, Real.exp (u*y) * box y := by
  have h := Linear.box_symm u (g := fun _ => 1) continuous_const (fun _ => rfl)
  simp only [one_mul] at h
  rw [h]
  have hp : 0 < 1 + u^2/18 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  have h' : u^2/20 ≤ 1 - (1 + u^2/18)⁻¹ := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
  apply le_trans (b := 1 + u^2/18)
  · rw [← Real.log_le_log_iff (Real.exp_pos _) hp, Real.log_exp]
    exact h'.trans hlog
  have hi := box_int (show Continuous (fun y : ℝ => y*y) by fun_prop)
  have hc := box_int (show Continuous (fun _ : ℝ => (1:ℝ)) by fun_prop)
  have he : 1 + u^2/18 = ∫ y, (1:ℝ) * box y + (u^2/6) * (y*y*box y) := by
    rw [integral_add hc (hi.const_mul _), integral_const_mul (u^2/6), Linear.box_one, Linear.box_sq]
    ring
  rw [he]
  apply integral_mono (hc.add (hi.const_mul _))
    (box_int (show Continuous (fun y => Real.cosh (u*y)) by fun_prop))
  intro y
  by_cases hy : |y| ≤ 1
  · have hz : |u*y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (by nlinarith [sq_abs u])
    have hb : 0 ≤ box y := indicator_nonneg (fun _ _ => by norm_num) _
    change 1 * box y + u^2 / 6 * (y*y*box y) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (cosh_lo hz) hb]
  · have h' : y ∉ Icc (-1:ℝ) 1 := fun h => hy (abs_le.mpr h)
    simp [box,h']

theorem mgf_eq (n : ℕ) (w : ℝ) :
    (∫ x : V n, Real.exp (w*diagProj x) * cube n x) =
      (∫ y, Real.exp (w/Real.sqrt n*y) * box y) ^ n := by
  have h := Linear.box_eq (fun _ : Fin n => fun y => Real.exp (w/Real.sqrt n*y))
  simp only [← Real.exp_sum, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  simp only [diagProj, div_eq_mul_inv] at h ⊢
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

theorem mgf_low (hn : 0 < n) (w : ℝ) (hw : w^2 ≤ n) :
    Real.exp (w^2/20) ≤ ∫ x : V n, Real.exp (w*diagProj x) * cube n x := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : (w/Real.sqrt n)^2 = w^2/n := by rw [div_pow, Real.sq_sqrt hn'.le]
  rw [mgf_eq]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (box_lo
    (show (w/Real.sqrt n)^2 ≤ 1 by rw [hs, div_le_iff₀ hn',one_mul]; exact hw)) n
  rw [← Real.exp_natCast_mul, hs, show (n:ℝ) * (w^2/n/20) = w^2/20 by field_simp] at h
  exact h

theorem mgf_high (hn : 0 < n) (w : ℝ) :
    (∫ x : V n, Real.exp (w*diagProj x) * cube n x) ≤ Real.exp (w^2/2) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [mgf_eq]
  have h := Linear.box_exp (w/Real.sqrt n)
  have h' := pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 n
  rw [← Real.exp_natCast_mul, div_pow, Real.sq_sqrt hn'.le,
      show (n:ℝ) * (w^2/n/2) = w^2/2 by field_simp] at h'
  exact h'

theorem mgf_split (hn : 0 < n) {s p w : ℝ} (hp : tail n s = p)
    (hw : 0 ≤ w) (hwn : w^2 ≤ n) :
    Real.exp (w^2/20) ≤ Real.exp (w*s) + 1 + Real.exp (2*w^2)*p := by
  let D := {x : V n | s < |diagProj x|}
  have hm : MeasurableSet D := measurableSet_lt measurable_const (by unfold diagProj; fun_prop)
  let E (z : ℝ) (x : V n) := Real.exp (z*diagProj x)*cube n x
  have hi (z) : Integrable (E z) :=
    Match.cube_product_int (g := fun x => Real.exp (z*diagProj x)) (by unfold diagProj; fun_prop)
  have hc := (cube_isLaw n).integrable
  have hA := hc.const_mul (Real.exp (w*s))
  have hB := (hi (2*w)).const_mul (Real.exp (-(2*w^2)))
  have hC := (hc.indicator hm).const_mul (Real.exp (2*w^2))
  have hpoint (x : V n) : E w x ≤ Real.exp (w*s)*cube n x +
      Real.exp (-(2*w^2))*E (2*w) x + Real.exp (2*w^2)*D.indicator (cube n) x := by
    unfold E
    have hx := (cube_isLaw n).nonneg x
    rw [← mul_assoc (Real.exp (-(2*w^2))), ← Real.exp_add]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      rcases le_total (w*diagProj x) (2*w^2) with hl|hl
      · exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) hx)
      have hl' : w*diagProj x ≤ -(2*w^2)+2*w*diagProj x := by linarith
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl') hx)) (by positivity)
    · rw [indicator_of_notMem h, mul_zero, add_zero]
      have hl : diagProj x ≤ s := (le_abs_self _).trans (le_of_not_gt h)
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hw)) hx)
        (by positivity)
  have h := integral_mono (hi w) ((hA.add hB).add hC) hpoint
  simp only [Pi.add_apply] at h
  have hAB : Integrable (fun x => Real.exp (w*s)*cube n x + Real.exp (-(2*w^2))*E (2*w) x) := hA.add hB
  rw [integral_add hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul, (cube_isLaw n).mass, mul_one, integral_indicator hm] at h
  have hD : (∫ x in D, cube n x) = p := hp
  rw [hD] at h
  have h' := mul_le_mul_of_nonneg_left (mgf_high hn (2*w)) (Real.exp_pos (-(2*w^2))).le
  rw [← Real.exp_add, show -(2*w^2)+(2*w)^2/2 = 0 by ring, Real.exp_zero] at h'
  unfold E at h
  linarith only [h, h', mgf_low hn w hwn]

def depth (n : ℕ) (p : ℝ) := min (n:ℝ) (Real.log (1/p))

theorem threshold_sq (hn : 0 < n) {s p : ℝ} (_hs : 0 < s) (hp : tail n s = p)
    (hp0 : 0 < p) (hb : 480 ≤ depth n p) : depth n p / 6400 ≤ s^2 := by
  let w := Real.sqrt (depth n p / 4)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = depth n p / 4 := Real.sq_sqrt (by linarith)
  have h := mgf_split hn hp hw (by linarith [show depth n p ≤ n from min_le_left _ _])
  have hl : Real.exp (2*w^2)*p ≤ 1 := by
    rw [← le_div_iff₀ hp0, ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]
    linarith [show depth n p ≤ Real.log (1/p) from min_le_right _ _]
  have ht : w/40 ≤ s := by
    by_contra! hh
    have ht : Real.exp (w*s) ≤ Real.exp (w^2/40) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hy := Real.add_one_le_exp (w^2/40)
    rw [show w^2/20 = w^2/40+w^2/40 by ring, Real.exp_add] at h
    nlinarith [sq_nonneg (Real.exp (w^2/40) - 2)]
  nlinarith [pow_le_pow_left₀ (by positivity) ht 2]

end Diagonal.Transition.CapOrder
