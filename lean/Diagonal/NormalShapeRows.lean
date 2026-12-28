-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.RowShape
public import Diagonal.Mixture

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape
open GaussianRows Envelope
namespace NormalShape

variable {k : ℕ} {t : ℝ} {p w : V k} {C U : Sq k}

theorem mStar_pos : 0 < mStar 0 := by
  have he : mStar 0 = ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by simp [mStar]
  rw [he]
  refine lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg abs_nonneg
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs).mp h.symm
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨x,hx,hx'⟩ := (hz.and ((gaussianReal 0 1).ae_ne 0)).exists
  exact (abs_pos.mpr hx').ne' hx

theorem row_integrable (c : V k) :
    Integrable (fun g : V k => |∑ j, c j * g j|) (normalVec k) :=
  (integrable_finsetSum _ fun j _ => (coord_integrable j).const_mul (c j)).abs

theorem R_integrable (p w : V k) (u : Fin k → V k) :
    Integrable (R p w u) (normalVec k) :=
  integrable_finsetSum _ fun i _ =>
    (row_integrable (fun j => w j * u j i)).const_mul (Real.sqrt (p i))

/-- The weighted row estimate for total mass at most one. Increasing any
one weight to absorb the missing mass can only increase the tilted mean. -/
theorem tilted_bound (a : Fin k) (ht : 0 ≤ t) (hm : mStar 0 / 3 ≤ mStar t)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, w j ≤ w a) (htr : ∑ j, w j ≤ 1)
    {u : Fin k → V k} (hu : ∀ j, ∑ i, u j i ^ 2 = 1) :
    (∫ g, R p w u g * tilt t a g ∂normalVec k) ≤ mStar t := by
  let q := fun i => p i + if i = a then 1 - ∑ j, p j else 0
  have hq (i) : p i ≤ q i := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr hs
    · exact le_rfl
  have hsum : ∑ i, q i = 1 := by simp [q, Finset.sum_add_distrib]
  obtain ⟨hi,h⟩ := weighted_rows a ht hm (singleRowBound ht a)
    (fun i => (hp i).trans (hq i)) hsum hw ha htr hu
  refine le_trans (integral_mono (tilt_integrable a ht (R_integrable p w u)) hi ?_) h
  intro g
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hq i)) (abs_nonneg _)

/-- At zero tilt, the row estimate recovers the weighted sum of row lengths. -/
theorem mean_bound (a : Fin k) (p : V k) (hU : U * Uᵀ = 1)
    (he : C * U = U * diagonal w) :
    (∫ g, R p w Uᵀ g ∂normalVec k) ≤ mStar 0 * size p C := by
  unfold R size
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ => ?_
    let c := fun j => w j * U i j
    have h := singleRowBound (t := 0) le_rfl a c
    have hq : rowSq a (mStar 0 / mStar 0) c = ∑ j, c j ^ 2 := by
      rw [rowSq, div_self mStar_pos.ne', one_mul]
      exact Finset.add_sum_erase Finset.univ (fun j => c j ^ 2) (Finset.mem_univ a)
    simp only [tilt, neg_zero, zero_mul, Real.exp_zero, mul_one, hq] at h
    rw [integral_const_mul, mul_left_comm, row_spectrum hU he]
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  · intro i _
    exact (row_integrable (fun j => w j * U i j)).const_mul _

theorem rotated_payoff (b : ℝ) (p : V k) (hU : U * Uᵀ = 1)
    (he : C * U = U * diagonal w) :
    (∫ g, Real.exp (-(b / (2 * Real.sqrt 3)) * R p w Uᵀ g) ∂normalVec k) = payoff b p C := by
  let h (x : V k) := kernel16 b p (C *ᵥ x)
  have hc : Continuous h := (kernel_continuous b p).comp (mulVec_cont C)
  have heq (x : V k) :
      Real.exp (-(b / (2 * Real.sqrt 3)) * R p w Uᵀ x) = h (U *ᵥ x) := by
    unfold h kernel16 R
    rw [mulVec_mulVec, he]
    simp only [mulVec, dotProduct, mul_diagonal, transpose_apply, mul_comm (w _)]
  calc
    _ = ∫ x, h x ∂(normalVec k).map U.mulVec := by
      rw [integral_map (mulVec_cont U).measurable.aemeasurable hc.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall heq)
    _ = _ := by rw [normal_rotate U hU]; rfl

end NormalShape
end Diagonal.Shape
