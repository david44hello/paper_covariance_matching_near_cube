-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Crossing
public import Diagonal.Criterion
public import Diagonal.CapOrder

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open ProbabilityTheory

/-- Evaluation of the absolute first moment at variance one third. -/
theorem Gaussian_absolute :
    (∫ x : ℝ, |1 / Real.sqrt 3 * x| ∂gaussianReal 0 1) = 2 * bound 0 := by
  let h := fun x : ℝ => x * Real.exp (-(1/2) * x^2)
  have hi : (∫ x in Ioi (0:ℝ), h x) = 1 := by
    have e := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
      (by norm_num : (-1:ℝ) < 1) (by norm_num : (0:ℝ) < 1/2)
    norm_num [show -((1:ℝ)+1)/2 = -1 by norm_num,Real.rpow_neg_one] at e
    simpa only [h,neg_mul] using e
  have he : (∫ x : ℝ, h |x|) = 2 := by rw [integral_comp_abs,hi,mul_one]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hp (x : ℝ) : gaussianPDFReal 0 1 x • |1 / Real.sqrt 3 * x| =
      (Real.sqrt (6*Real.pi))⁻¹ * h |x| := by
    simp only [h,smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 3),sq_abs]
    rw [show 6*Real.pi = 2*Real.pi*3 by ring, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*Real.pi)]
    rw [show -x^2/2 = -(1/2)*x^2 by ring]
    ring
  simp_rw [hp]
  rw [integral_const_mul,he,bound,ite_eq_left rfl,one_div,mul_comm]

def clip (R x : ℝ) := min |x| R
@[fun_prop] theorem clip_cont (R) : Continuous (clip R) := by unfold clip; fun_prop

theorem clip_approx {R : ℝ} (hR : 0 < R) (u : V n) (hu : u ⬝ᵥ u = 1) :
    |absoluteProjection u - avg (fun x => clip R (u ⬝ᵥ x))| ≤ 1/(3*R) := by
  have he : avg (fun x => (1/R) * (u ⬝ᵥ x)^2) = 1/(3*R) := by
    rw [avg_mul]
    have hh : avg (fun x => (u ⬝ᵥ x)^2) = 1/3 := by
      have hs : (∑ i, u i^2) = 1 := by simpa only [sq,dotProduct] using hu
      rw [← hs]
      exact Match.cube_second u
    rw [hh]
    ring
  rw [← he]
  change |avg (fun x => |u ⬝ᵥ x|) - _| ≤ _
  refine avg_err (good_cont (by unfold dotProduct; fun_prop))
    (good_cont (by unfold dotProduct; fun_prop)) (good_cont (by unfold dotProduct; fun_prop)) ?_
  intro x _
  unfold clip
  generalize u ⬝ᵥ x = t
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  rcases le_total |t| R with h|h
  · rw [min_eq_left h, sub_self]; positivity
  rw [min_eq_right h,one_div,le_inv_mul_iff₀ hR]
  nlinarith [sq_abs t, mul_le_mul_of_nonneg_right h (abs_nonneg t), sq_nonneg R]

theorem axis_weak :
    Tendsto (fun n => proj (axis n)) atTop (𝓝 (gauss 1)) := by
  have ht := (sqrt_top (N := id) tendsto_id).inv_tendsto_atTop
  refine central_limit (N:=id) axis ht (Eventually.of_forall fun n i => ?_) ?_
  · change |(Real.sqrt n)⁻¹| ≤ (Real.sqrt n)⁻¹
    rw [abs_of_nonneg (by positivity)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (1:ℝ)^2 = energy (axis n)
  rw [one_pow,energy]
  simp only [sq]
  exact (axis_unit hn).symm

theorem clip_limit {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => avg (fun x => clip R (axis n ⬝ᵥ x))) atTop
      (𝓝 (∫ x : ℝ, clip R (1 / Real.sqrt 3 * x) ∂gaussianReal 0 1)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (clip R) (clip_cont R) R
    (by intro x; rw [Real.norm_eq_abs,clip,abs_of_nonneg (le_min (abs_nonneg _) hR.le)]
        exact min_le_right _ _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp axis_weak f
  have he (n : ℕ) : (∫ x, f x ∂(proj (axis n) : Measure ℝ)) =
      avg (fun x => clip R (axis n ⬝ᵥ x)) := by
    rw [proj,ProbabilityMeasure.toMeasure_map,integral_map
      (by apply Measurable.aemeasurable; unfold dotProduct; fun_prop)
      f.continuous.aestronglyMeasurable,int_μ]
    simp only [smul_eq_mul,mul_comm (cube _ _)]
    rfl
  simp_rw [he] at h
  rw [gauss,ProbabilityMeasure.toMeasure_map,integral_map
    (by apply Measurable.aemeasurable; fun_prop) f.continuous.aestronglyMeasurable] at h
  exact h

theorem axis_limit : AxisLimit := by
  have hi : Integrable (fun x : ℝ => |1 / Real.sqrt 3 * x|) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [Gaussian_absolute,bound,ite_eq_left rfl]; positivity)
  have ht : Tendsto (fun m : ℕ =>
      ∫ x : ℝ, clip m (1 / Real.sqrt 3 * x) ∂gaussianReal 0 1) atTop (𝓝 (2*bound 0)) := by
    rw [← Gaussian_absolute]
    refine tendsto_integral_of_dominated_convergence _ (fun _ => by fun_prop) hi
      (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs,clip,abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg m))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop |1/Real.sqrt 3*x|)] with m hm
      exact (min_eq_left hm).symm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : Tendsto (fun m : ℕ => 1 / (3 * (m:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have he : 0 < ε/3 := by positivity
  obtain ⟨m,hm,h1,h2⟩ := ((eventually_gt_atTop 0).and
    ((hu.eventually_lt_const he).and (Metric.tendsto_nhds.mp ht _ he))).exists
  have hp : 0 < (m:ℝ) := by positivity
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp (clip_limit hp) _ he] with n hn h
  have h3 := clip_approx hp (axis n) (axis_unit hn)
  rw [Real.dist_eq] at h h2 ⊢
  rw [abs_lt] at h h2 ⊢
  constructor <;> linarith [abs_le.mp h3]

end Diagonal.Transition.Crossing
