-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Initial
public import Diagonal.MixtureNormal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace Diagonal.GaussianRows.Mixture

/-! §15. Mix the Gaussian row formula over the auxiliary normal,
then apply Cauchy–Schwarz to the two scale factors. -/

variable {k : ℕ} {t : ℝ}

private lemma tilt_mixture (a : Fin k) (ht : 0 ≤ t) (g : V k) :
    tilt t a g = ∫ h, kernel (t * g a) h ∂gaussianReal 0 1 := by
  rw [tilt, neg_mul, ← laplace_kernel (mul_nonneg ht (abs_nonneg (g a)))]
  simp only [kernel, mul_pow, sq_abs]

theorem mixture_row (a : Fin k) (ht : 0 ≤ t) (c : V k) :
    (∫ g, |row c g| * tilt t a g ∂normalVec k) =
      mStar 0 * ∫ h, scale t h * Real.sqrt (variance a c t h) ∂gaussianReal 0 1 := by
  have hi : Integrable (row c) (normalVec k) :=
    integrable_finsetSum _ fun j _ => (coord_integrable j).const_mul (c j)
  have hint : Integrable (fun p : V k × ℝ => |row c p.1| * kernel (t * p.1 a) p.2)
      ((normalVec k).prod (gaussianReal 0 1)) := by
    have hg : Measurable (fun p : V k × ℝ => kernel (t * p.1 a) p.2) := by
      unfold kernel
      fun_prop
    have hb (p : V k × ℝ) : ‖kernel (t * p.1 a) p.2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
      exact kernel_le_one _ _
    exact (hi.abs.comp_fst (gaussianReal 0 1)).mul_bdd
      hg.aestronglyMeasurable (Eventually.of_forall hb)
  simp_rw [tilt_mixture a ht, ← integral_const_mul]
  rw [integral_integral_swap hint]
  simp_rw [kernel_row]

/-- The distinguished coordinate gives the exact second moment of scale. -/
theorem moment (a : Fin k) (ht : 0 ≤ t) :
    mStar t = mStar 0 * ∫ h, scale t h ^ 2 ∂gaussianReal 0 1 := by
  let c : V k := Pi.single a 1
  have he (g : V k) : row c g = g a := by simp [row, c, Pi.single_apply]
  have hz : tailSq a c = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [c, (Finset.mem_erase.mp hj).1]
  have hv (h : ℝ) : Real.sqrt (variance a c t h) = scale t h := by
    simp [variance, hz, c, Real.sqrt_sq (scale_pos t h).le]
  have hm : (∫ g, |g a| * tilt t a g ∂normalVec k) = mStar t :=
    coord_integral a (fun x => |x| * Real.exp (-t * |x|)) (by fun_prop)
  simpa only [he, hm, hv, ← sq] using mixture_row a ht c

private lemma scale_sq_integrable (t : ℝ) :
    Integrable (fun h => scale t h ^ 2) (gaussianReal 0 1) := by
  refine Envelope.bounded_integrable (by unfold scale; fun_prop) (fun _ => sq_nonneg _) ?_
  exact fun h => pow_le_one₀ (scale_pos t h).le (scale_le_one _ _)

/-- Cauchy–Schwarz in the auxiliary normal variable. -/
private lemma cauchy (a : Fin k) (c : V k) (t : ℝ) :
    (∫ h, scale t h * Real.sqrt (variance a c t h) ∂gaussianReal 0 1) ≤
      Real.sqrt (∫ h, scale t h ^ 2 ∂gaussianReal 0 1) *
        Real.sqrt ((∫ h, scale t h ^ 2 ∂gaussianReal 0 1) * c a ^ 2 + tailSq a c) := by
  have hi := scale_sq_integrable t
  have hv : Integrable (variance a c t) (gaussianReal 0 1) :=
    (hi.mul_const (c a ^ 2)).add (integrable_const (tailSq a c))
  have h₁ : MemLp (scale t) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq (by unfold scale; fun_prop)]
    exact hi
  have h₂ : MemLp (fun h => Real.sqrt (variance a c t h)) (ENNReal.ofReal 2)
      (gaussianReal 0 1) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq (by unfold variance scale; fun_prop)]
    simpa only [Real.sq_sqrt (variance_nonneg _ _ _ _)] using hv
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun h => (scale_pos t h).le)
    (Eventually.of_forall fun h => Real.sqrt_nonneg (variance a c t h)) h₁ h₂
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (variance_nonneg _ _ _ _)] at H
  have he : (∫ h, variance a c t h ∂gaussianReal 0 1) =
      (∫ h, scale t h ^ 2 ∂gaussianReal 0 1) * c a ^ 2 + tailSq a c := by
    unfold variance
    rw [integral_add (hi.mul_const _) (integrable_const _), integral_mul_const]
    simp
  rwa [he] at H

end Diagonal.GaussianRows.Mixture

namespace Diagonal.GaussianRows
open Mixture

/-- The single-row comparison holds for every nonnegative tilt. -/
theorem singleRowBound {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (a : Fin k) :
    SingleRowBound t a := by
  intro c
  change (∫ g, |row c g| * tilt t a g ∂normalVec k) ≤ _
  rw [mixture_row a ht c]
  refine (mul_le_mul_of_nonneg_left (cauchy a c t) (mStar_nonneg 0)).trans_eq ?_
  let A := ∫ h, Mixture.scale t h ^ 2 ∂gaussianReal 0 1
  have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hD : 0 ≤ tailSq a c := by unfold tailSq; positivity
  have hm : mStar t = mStar 0 * A := moment a ht
  have hr := div_nonneg (mStar_nonneg 0) (mStar_nonneg t)
  have hx : 0 ≤ rowSq a (mStar 0 / mStar t) c := by unfold rowSq; positivity
  have he : mStar t ^ 2 * (mStar 0 / mStar t) = mStar t * mStar 0 := by
    by_cases hz : mStar t = 0
    · simp [hz]
    · field_simp
  apply (sq_eq_sq₀ (mul_nonneg (mStar_nonneg 0) (by positivity))
    (mul_nonneg (mStar_nonneg t) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (show 0 ≤ A * c a ^ 2 + tailSq a c
    by positivity), mul_pow, Real.sq_sqrt hx]
  change _ = mStar t ^ 2 * (c a ^ 2 + mStar 0 / mStar t * tailSq a c)
  rw [mul_add (mStar t ^ 2), ← mul_assoc (mStar t ^ 2) (mStar 0 / mStar t), he, hm]
  ring

/-- §15, the row comparison for the initial Gaussian envelope theorem. -/
theorem rowComparison_of_nonneg {b : ℝ} (hb : 0 ≤ b) : rowComparison b :=
  fun a => singleRowBound (by positivity) a

/-- The initial-range envelope formula with all Gaussian inputs discharged. -/
theorem envelope_eq_of_initial {b : ℝ} (hb : 0 ≤ b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3))) :
    Psi b = Phi b :=
  envelope_eq hb hm (rowComparison_of_nonneg hb)

end Diagonal.GaussianRows
