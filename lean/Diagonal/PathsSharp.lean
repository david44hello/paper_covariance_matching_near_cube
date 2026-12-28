-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Affinity
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

/-! The sharp interval constant. Three differentiations give the bound
without any appeal to a Taylor approximation or infinite product. -/

private theorem grow {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(hf y).deriv]
    exact hg y (interior_subset hy)
  exact hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx

private theorem hyper_one (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x * Real.cosh x - Real.sinh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t)
      (y * Real.sinh y) y := by
    intro y
    convert ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
      (Real.hasDerivAt_sinh y) using 1
    ring
  simpa using grow hd (fun y hy => mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy)) hx

private theorem hyper_two (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (1+x^2/3)*Real.sinh x - x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t => (1+t^2/3)*Real.sinh t - t * Real.cosh t)
      (y/3 * (y * Real.cosh y - Real.sinh y)) y := by
    intro y
    have h := hasDerivAt_id' y
    convert ((((h.pow 2).div_const 3).const_add 1).mul (Real.hasDerivAt_sinh y)).sub
      (h.mul (Real.hasDerivAt_cosh y)) using 1
    simp only [Pi.pow_apply]
    ring
  simpa using grow hd (fun y hy => mul_nonneg (by positivity) (hyper_one y hy)) hx



theorem sharp_sinh (x : ℝ) (hx : 0 < x) :
    Real.sinh x ≤ x * Real.exp (x^2/6) := by
  let F (y : ℝ) := Real.sinh y / y * Real.exp (-(y^2/6))
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt F
      (-((1+y^2/3)*Real.sinh y - y * Real.cosh y) / y^2 * Real.exp (-(y^2/6))) y := by
    intro y hy
    have h := hasDerivAt_id' y
    unfold F
    convert ((Real.hasDerivAt_sinh y).div h hy.ne').mul
      (((h.pow 2).div_const 6).neg.exp) using 1
    simp only [Pi.pow_apply, Pi.div_apply, Pi.neg_apply]
    field_simp
    ring
  have hm : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : 0 < y := interior_subset hy
    rw [(hd y hy').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hyper_two y hy'.le)) (sq_nonneg _))
      (Real.exp_nonneg _)
  have ht : Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[>] 0) (𝓝 1) := by
    have hh := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hh.mono_left (nhdsGT_le_nhdsNE 0)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have he : Continuous (fun y : ℝ => Real.exp (-(y^2/6))) := by fun_prop
    simpa [F] using ht.mul (he.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0))
  have hu : F x ≤ 1 := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
      with y hy h
    exact hm hy hx (le_of_lt h)
  unfold F at hu
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul,
    div_le_iff₀ hx, mul_comm] at hu
  exact hu

theorem line_mgf (a : ℝ) :
    (∫ t, Real.exp (a*t) * line t) ≤ Real.exp (a^2/6) := by
  by_cases ha : a = 0
  · simp [ha, line_mass]
  have he : (fun t => Real.exp (a*t) * line t) =
      (Icc (-1 : ℝ) 1).indicator (fun t => Real.exp (a*t) * (1/2)) := by
    ext t
    simp [line,indicator,abs_le,mul_ite]
  rw [he, integral_indicator measurableSet_Icc, integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left Real.exp ha, integral_exp, smul_eq_mul,
    mul_neg_one, mul_one]
  rcases lt_or_gt_of_ne ha with h | h
  · have hh := sharp_sinh (-a) (by linarith)
    rw [Real.sinh_eq, neg_neg, neg_sq] at hh
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff_of_neg h]
    nlinarith
  · have hh := sharp_sinh a h
    rw [Real.sinh_eq] at hh
    field_simp
    linarith

end Diagonal.Paths
