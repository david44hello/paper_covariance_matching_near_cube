-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeNormal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {k : ℕ} {b : ℝ}

/-- The scalar Gaussian factor, including zero eigenvalues. -/
theorem gaussian_sq_factor (u : ℝ) :
    (∫ x, Real.exp (-(u * x)^2 / 2) ∂gaussianReal 0 1) =
      (Real.sqrt (1 + u^2))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (-(u * x)^2 / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((1 + u^2) / 2) * x^2) := by
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / ((1 + u ^ 2) / 2) = 2 * Real.pi / (1 + u ^ 2) by rw [div_div_eq_mul_div, mul_comm],
    Real.sqrt_div (by positivity), ← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]

theorem scalar_factor_lower {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ ∫ x, Real.exp (-(u * x)^2 / 2) ∂gaussianReal 0 1 := by
  rw [gaussian_sq_factor, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  refine le_trans (b := u + 1) (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    (Real.add_one_le_exp u)

/-- Orthogonal eigenbasis in ordinary real coordinates. -/
theorem psd_eigenbasis {C : Sq k} (hC : C.PosSemidef) :
    ∃ (U : Sq k) (l : V k), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      C * U = U * diagonal l ∧ (∀ i, 0 ≤ l i) ∧ ∑ i, l i = C.trace := by
  let U := hC.1.eigenvectorUnitary
  have hs : (U.val)ᵀ = star U.val := by ext i j; simp
  refine ⟨U.val, hC.1.eigenvalues, ?_, ?_, ?_, hC.eigenvalues_nonneg, ?_⟩
  · rw [hs]
    exact U.property.2
  · rw [hs]
    exact U.property.1
  · have h : C = U.val * diagonal hC.1.eigenvalues * star U.val := by
      simpa [Unitary.conjStarAlgAut_apply, U] using hC.1.spectral_theorem
    calc
      _ = U.val * diagonal hC.1.eigenvalues * star U.val * U.val :=
        congrArg (· * U.val) h
      _ = _ := by rw [Matrix.mul_assoc, U.property.1, Matrix.mul_one]
  · simpa using hC.1.trace_eq_sum_eigenvalues.symm

theorem rotated_sum_sq (U : Sq k) (hu : Uᵀ * U = 1) (x : V k) :
    (∑ i, (U *ᵥ x) i ^ 2) = ∑ i, x i ^ 2 := by
  simp_rw [pow_two]
  change (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]

/-- Integrating in the eigenbasis replaces the determinant by a product
of scalar factors. Its logarithmic cost is at most r times the trace. -/
theorem quadratic_lower {C : Sq k} (hC : C.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r * C.trace) ≤
      ∫ x, Real.exp (-(r^2 / 2) * ∑ i, (C *ᵥ x) i ^ 2) ∂normalVec k := by
  obtain ⟨U, l, hU, hU', hCU, hl, ht⟩ := psd_eigenbasis hC
  let f := fun x : V k => Real.exp (-(r^2 / 2) * ∑ i, (C *ᵥ x) i ^ 2)
  let g (i : Fin k) (x : ℝ) := Real.exp (-((r * l i) * x)^2 / 2)
  have hm : Continuous f := by
    have h := mulVec_cont C
    unfold f
    fun_prop
  have he (x : V k) : f (U *ᵥ x) = ∏ i, g i (x i) := by
    have hd (i : Fin k) : (diagonal l *ᵥ x) i = l i * x i := by
      simp [mulVec, dotProduct, diagonal_apply]
    unfold f g
    rw [mulVec_mulVec, hCU, ← mulVec_mulVec, rotated_sum_sq U hU',
      Finset.mul_sum, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd]
    ring
  calc
    _ = ∏ i, Real.exp (-(r * l i)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ht, neg_mul]
    _ ≤ ∏ i, ∫ x, g i x ∂gaussianReal 0 1 :=
      Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun i _ => scalar_factor_lower (mul_nonneg hr (hl i)))
    _ = ∫ x, ∏ i, g i (x i) ∂normalVec k := (integral_fintype_prod_eq_prod g).symm
    _ = ∫ y, f y ∂(normalVec k).map U.mulVec := by
      rw [integral_map (mulVec_cont U).measurable.aemeasurable hm.aestronglyMeasurable]
      simp_rw [he]
    _ = _ := by rw [normal_rotate U hU]

theorem kernel_lower (p y : V k) (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    {r : ℝ} (hr : 0 < r) (hbr : b^2 = r^3) :
    Real.exp (-r / 24) * Real.exp (-(r^2 / 2) * ∑ i, y i ^ 2) ≤ kernel16 b p y := by
  let s := ∑ i, Real.sqrt (p i) * |y i|
  let t := b / (2 * Real.sqrt 3)
  have hsum : s ^ 2 ≤ ∑ i, y i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (p i)) (fun i => |y i|)
    simpa only [Real.sq_sqrt (hp _).le, sq_abs, ht, one_mul] using h
  have htt : t^2 = r^3 / 12 := by
    unfold t
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hbr]
    norm_num
  rw [kernel16, ← Real.exp_add, Real.exp_le_exp]
  change -r / 24 + -(r ^ 2 / 2) * (∑ i, y i ^ 2) ≤ -t * s
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  nlinarith [sq_nonneg (t - r^2 * s), mul_le_mul_of_nonneg_left hsum (sq_nonneg (r^2))]

theorem cube_power (hb : 0 < b) : b ^ 2 = (b ^ (2 / 3 : ℝ)) ^ 3 := by
  rw [← Real.rpow_mul_natCast hb.le]
  norm_num

/-- A dimension-independent quantitative lower bound on the entire infimum. -/
theorem exp_le_Psi (hb : 0 < b) :
    Real.exp (-(25 / 24) * b ^ (2 / 3 : ℝ)) ≤ Psi b := by
  let r := b ^ (2 / 3 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  refine le_ciInf fun M => le_trans ?_ (unrotated_le_F hb.le M.p M.C)
  let f := fun x : V M.k => Real.exp (-(r^2 / 2) * ∑ i, (M.C *ᵥ x) i ^ 2)
  have hmf := mulVec_cont M.C
  have hi : Integrable f (normalVec M.k) := by
    apply bounded_integrable (by fun_prop) (fun _ => (Real.exp_pos _).le)
    intro x
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ = Real.exp (-r / 24) * Real.exp (-r * M.C.trace) := by
      rw [← Real.exp_add, M.tr]
      unfold r
      congr 1
      ring
    _ ≤ Real.exp (-r / 24) * ∫ x, f x ∂normalVec M.k :=
      mul_le_mul_of_nonneg_left (quadratic_lower M.psd hr.le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (hi.const_mul _) (kernel_integrable hb.le M.p hmf.measurable)
        (fun x => kernel_lower M.p _ M.positive M.total hr (cube_power hb))

end Envelope
end Diagonal
