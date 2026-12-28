-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchRows
public import Diagonal.LinearProduct

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open ProbabilityTheory

namespace Diagonal.Match.QuadraticMGF

variable {n : ℕ}

/-- The density and the normalized set integral give the same cube average. -/
theorem cube_avg (g : Density n) :
    (∫ x, g x * cube n x) = (∫ x in Q n, g x) * ((2 : ℝ)^n)⁻¹ := by
  have he : (fun x => g x * cube n x) =
      (Q n).indicator (fun x => g x * ((2 : ℝ)^n)⁻¹) := by
    ext x
    by_cases hx : x ∈ Q n <;> simp [cube, uniform, hx, volume_Q]
  rw [he, integral_indicator (Q_body _).1.measurableSet, integral_mul_const]

/-- A centered variable ranging in [-2,2] can be bounded by the chord
joining the two endpoint exponentials, regardless of the sign of a. -/
theorem box_diag (a : ℝ) :
    (∫ y, Real.exp (a * (3 * (y*y) - 1)) * Linear.box y) ≤
      Real.exp ((2*a)^2/2) := by
  let p := Real.exp (2*a)
  let q := Real.exp (-(2*a))
  let u := 3 * (p-q) / 4
  let v := (p+3*q) / 4
  have h (y : ℝ) (hy : |y| ≤ 1) :
      Real.exp (a * (3 * (y*y)-1)) ≤ u * (y*y) + v := by
    have hy' : y*y ≤ 1 := by simpa [sq] using (sq_le_sq.mpr (by simpa using hy : |y| ≤ |(1:ℝ)|) :
      y^2 ≤ (1:ℝ)^2)
    have hc := convexOn_exp.2 (mem_univ (2*a)) (mem_univ (-(2*a)))
      (show 0 ≤ (3*(y*y)+1)/4 by nlinarith)
      (show 0 ≤ (3-3*(y*y))/4 by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    convert hc using 1
    · congr 1
      ring
    · unfold u v p q
      ring
  have hi : Integrable (fun y => Real.exp (a * (3 * (y*y)-1)) * Linear.box y) := by
    have he : (fun y : ℝ => Real.exp (a * (3 * (y*y)-1)) * Linear.box y) =
        (Icc (-1:ℝ) 1).indicator (fun y => Real.exp (a * (3 * (y*y)-1)) * (1/2)) := by
      ext y
      simp [Linear.box, indicator, mul_ite]
    rw [he]
    exact (show Continuous (fun y : ℝ => Real.exp (a * (3 * (y*y)-1)) * (1/2)) by
      fun_prop).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hj : Integrable (fun y => (y*y) * Linear.box y) :=
    Integrable.of_integral_ne_zero (by rw [Linear.box_sq]; norm_num)
  have hk : Integrable (fun y => (1:ℝ) * Linear.box y) :=
    Integrable.of_integral_ne_zero (by rw [Linear.box_one]; norm_num)
  refine (integral_mono hi ((hj.const_mul u).add (hk.const_mul v)) ?_).trans ?_
  · intro y
    change _ ≤ u * (y*y*Linear.box y) + v * (1*Linear.box y)
    by_cases hy : y ∈ Icc (-1:ℝ) 1
    · simpa only [add_mul, mul_assoc, one_mul] using
        mul_le_mul_of_nonneg_right (h y (abs_le.mpr hy))
          (show 0 ≤ Linear.box y by simp [Linear.box, hy])
    · simp [Linear.box, hy]
  · simp only [Pi.add_apply]
    rw [integral_add (hj.const_mul u) (hk.const_mul v), integral_const_mul, integral_const_mul,
      Linear.box_sq, Linear.box_one]
    refine le_trans (le_of_eq ?_) (Real.cosh_le_exp_half_sq (2*a))
    rw [Real.cosh_eq]
    unfold u v p q
    ring

def diag (A : Mat n) (x : V n) := ∑ i, A i i * (3 * (x i * x i) - 1)

theorem diag_cont (A : Mat n) : Continuous (diag A) := by
  unfold diag
  exact continuous_finsetSum _ fun i _ => by fun_prop

theorem diag_mgf {A : Mat n} (ha : frob A = 1) :
    (∫ x, Real.exp (diag A x / 24) * cube n x) ≤ 2 := by
  have he (x : V n) : diag A x / 24 =
      ∑ i, A i i / 24 * (3 * (x i * x i) - 1) := by
    unfold diag
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he, Real.exp_sum]
  rw [Linear.box_eq (fun i y => Real.exp (A i i / 24 * (3 * (y*y)-1)))]
  refine (Finset.prod_le_prod₀ ?_ (fun i _ => box_diag (A i i / 24))).trans ?_
  · intro i _
    apply integral_nonneg
    intro y
    exact mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => by norm_num) _)
  rw [← Real.exp_sum]
  have hs : (∑ i, (2 * (A i i / 24))^2 / 2) ≤ (1 : ℝ)/2 := by
    calc
      _ ≤ ∑ i, (∑ j, A i j ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hl := Finset.single_le_sum (s := Finset.univ) (f := fun j => A i j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        nlinarith [sq_nonneg (A i i)]
      _ = _ := by rw [← Finset.sum_div, ← frob_sq, ha]; norm_num
  refine (Real.exp_le_exp.mpr hs).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- Scalar Gaussian comparison function for the squared linear form. -/
theorem gaussian_quarter :
    (∫ z, Real.exp (z^2/4) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h (z : ℝ) : gaussianPDFReal 0 1 z • Real.exp (z^2/4) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4) * z^2) := by
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / (1/4) = 2 * Real.pi * 2 by ring, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    inv_mul_cancel_left₀ (by positivity)]

theorem gaussian_linear (t : ℝ) :
    (∫ z, Real.exp (t*z) ∂gaussianReal 0 1) = Real.exp (t^2/2) := by
  have h : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  simpa [mgf] using mgf_gaussianReal h t

/-- A single scalar Gaussian variable linearizes the square. Fubini follows
from positivity and the resulting continuous function on the compact cube. -/
theorem linear_square {v : V n} (hv : (∑ j, v j ^ 2) ≤ 1) :
    (∫ x, Real.exp ((lin v x)^2 / 8) * cube n x) ≤ 2 := by
  let H := fun (x : V n) (z : ℝ) => Real.exp (lin v x / 2 * z) * cube n x
  have hm : Measurable (Function.uncurry H) :=
    ((((lin_cont v).measurable.comp measurable_fst).div_const 2).mul
      measurable_snd).exp.mul ((cube_isLaw n).upper.measurable.comp measurable_fst)
  have he (x : V n) :
      (∫ z, H x z ∂gaussianReal 0 1) = Real.exp ((lin v x)^2/8) * cube n x := by
    unfold H
    rw [integral_mul_const, gaussian_linear, show (lin v x / 2)^2 / 2 = (lin v x)^2/8 by ring]
  have hi : Integrable (Function.uncurry H) (volume.prod (gaussianReal 0 1)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro x
      have hz : Integrable (fun z => Real.exp (lin v x / 2 * z)) (gaussianReal 0 1) :=
        Integrable.of_integral_ne_zero (by rw [gaussian_linear]; positivity)
      exact hz.mul_const (cube n x)
    · have hn (x : V n) (z : ℝ) : ‖H x z‖ = H x z :=
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x))
      simp only [Function.uncurry_apply_pair, hn, he]
      exact cube_product_int (((lin_cont v).pow 2).div_const 8).rexp
  have hswap := integral_integral_swap hi
  simp_rw [he] at hswap
  rw [hswap]
  have hg : Integrable (fun z : ℝ => Real.exp (z^2/4)) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [gaussian_quarter]; positivity)
  refine (integral_mono hi.integral_prod_right hg ?_).trans ?_
  · intro z
    let w := (z / 2) • v
    have hw (x : V n) : H x z = Real.exp (Linear.dot w x) * cube n x := by
      unfold H w
      rw [Linear.dot_comm, Linear.dot_smul, Linear.dot_comm]
      change _ = Real.exp (z / 2 * lin v x) * _
      rw [show lin v x / 2 * z = z / 2 * lin v x by ring]
    change (∫ x, H x z) ≤ Real.exp (z^2/4)
    simp_rw [hw]
    refine (Linear.mgf_bounds w).2.trans (Real.exp_le_exp.mpr ?_)
    unfold w
    rw [Linear.dot_smul, Linear.dot_comm, Linear.dot_smul]
    have hd : Linear.dot v v ≤ 1 := by simpa [Linear.dot, sq] using hv
    nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg z), sq_nonneg z]
  · rw [gaussian_quarter]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

end Diagonal.Match.QuadraticMGF
