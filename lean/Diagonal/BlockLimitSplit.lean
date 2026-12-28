-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BlockLimitCLT
public import Diagonal.BlockLimitCorrection
public import Diagonal.BlockLimitTight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open ProbabilityTheory Matrix
namespace Diagonal.Envelope
open scoped Matrix.Norms.Frobenius

namespace BlockLimit
open Transition.Crossing
variable {n k : ℕ} {b : ℝ}

/-- The law of the sum of the residual and an independent Gaussian image. -/
def combine (A : Sq k) (z : V k × V k) : V k := A *ᵥ z.2 + z.1

@[fun_prop] theorem combine_cont (A : Sq k) : Continuous (combine A) :=
  ((mulVec_cont A).comp continuous_snd).add continuous_fst

def mixture (A : Sq k) (P : ProbabilityMeasure (V k)) :=
  (P.prod (normal k)).map (combine A)

theorem φ_mixture (A : Sq k) (P : ProbabilityMeasure (V k)) (t : V k) :
    φ (mixture A P) t = φ P t * ↑(Real.exp (-(energy (t ᵥ* A)) / 2)) := by
  have he (z : V k × V k) : osc t (combine A z) = osc t z.1 * osc (t ᵥ* A) z.2 := by
    rw [combine, add_comm, osc, dotProduct_add, dotProduct_mulVec, Complex.ofReal_add,
      add_mul, Complex.exp_add]
    rfl
  rw [← φ_normal, φ, mixture, ProbabilityMeasure.toMeasure_map, integral_map
    (combine_cont A).measurable.aemeasurable (osc_cont t).aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_prod]
  simp_rw [he]
  exact integral_prod_mul _ _

theorem mixture_integral (hb : 0 ≤ b) (A : Sq k) (P : ProbabilityMeasure (V k)) (p : V k) :
    (∫ y, kernel16 b p y ∂(mixture A P : Measure (V k))) =
      ∫ z, shifted b p A z ∂(P : Measure (V k)) := by
  rw [mixture, ProbabilityMeasure.toMeasure_map, integral_map
    (combine_cont A).measurable.aemeasurable (kernel_continuous _ _).aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_prod, integral_prod _ (kernel_integrable hb p
      (combine_cont A).measurable)]
  rfl

theorem compare_phi (M R : Rect k n) (t : V k) :
    dist (φ (law M) t)
        (φ (law R) t * ↑(Real.exp (-(energy (t ᵥ* M) - energy (t ᵥ* R)) / 2))) ≤
      |factor (t ᵥ* M) - factor (t ᵥ* R)| := by
  rw [φ_factor, φ_factor, ← Complex.ofReal_mul, dist_eq_norm,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc (factor (t ᵥ* R)), ← Real.exp_add,
    show -(energy (t ᵥ* R)) / 2 + -(energy (t ᵥ* M) - energy (t ᵥ* R)) / 2 =
      -(energy (t ᵥ* M)) / 2 by ring,
    ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (by have : 0 ≤ energy (t ᵥ* M) := by unfold energy; positivity
        linarith))

variable {N : Dims}

/-- Convergence of the residual and the projected variance difference suffice.
Neither array is required to have a limiting covariance. -/
theorem split_law (M R : ∀ i, Rect k (N i)) (A : Sq k)
    {P : ProbabilityMeasure (V k)} (hR : Tendsto (fun i => law (R i)) atTop (𝓝 P))
    (hbound : ∃ K : ℝ, ∀ᶠ i in atTop, ‖M i‖ ≤ K ∧ ‖R i‖ ≤ K)
    (hsmall : ∀ t : V k, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ∀ j, |(t ᵥ* M i) j - (t ᵥ* R i) j| < δ)
    (hdiff : ∀ t : V k,
      Tendsto (fun i => energy (t ᵥ* M i) - energy (t ᵥ* R i)) atTop (𝓝 (energy (t ᵥ* A)))) :
    Tendsto (fun i => law (M i)) atTop (𝓝 (mixture A P)) := by
  apply tendsto_iff.mpr
  intro t
  obtain ⟨K,hK⟩ := hbound
  have ht : 0 ≤ energy t := by unfold energy; positivity
  have he : ∀ᶠ i in atTop, energy (t ᵥ* M i) + energy (t ᵥ* R i) ≤
      1 + 2 * (energy t * K^2) := by
    filter_upwards [hK] with i hi
    have hb (T : Rect k (N i)) (h : ‖T‖ ≤ K) : energy (t ᵥ* T) ≤ energy t * K^2 :=
      (energy_bound T t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h 2) ht)
    linarith only [hb _ hi.1, hb _ hi.2]
  have hf := factor_stable (N := N) (fun i => t ᵥ* M i) (fun i => t ᵥ* R i)
    (by positivity) he (hsmall t)
  have hl : Tendsto (fun i => φ (law (R i)) t *
      ↑(Real.exp (-(energy (t ᵥ* M i) - energy (t ᵥ* R i)) / 2))) atTop
      (𝓝 (φ (mixture A P) t)) := by
    rw [φ_mixture]
    exact (tendsto_iff.mp hR t).mul ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp ((hdiff t).neg.div_const 2)))
  apply hl.congr_dist
  have hf' := hf.abs
  rw [abs_zero] at hf'
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hf'
  rw [dist_comm]
  exact compare_phi _ _ _

end BlockLimit
end Diagonal.Envelope

