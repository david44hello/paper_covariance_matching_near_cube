-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Mixture
public import Diagonal.CrossingZeroAxis
public import Diagonal.Rigidity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace InitialUnit

open ProbabilityTheory

/-! Gaussian moments and the interval from zero to one in §15. -/

theorem gaussian_abs_integrable :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
  (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs

theorem gaussian_sq_integrable :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

theorem gaussian_second_moment :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa only [sub_zero, NNReal.coe_one] using hv

theorem mStar_integrable {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ => |x| * Real.exp (-t * |x|)) (gaussianReal 0 1) := by
  refine gaussian_abs_integrable.mul_bdd (g := fun x => Real.exp (-t * |x|)) (c := 1)
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (abs_nonneg _))

/-- Connection between `mStar 0` and the zero-regime constant `1 / √(6π)`. -/
theorem mStar_zero_div :
    mStar 0 / (2 * Real.sqrt 3) = 1 / Real.sqrt (6 * Real.pi) := by
  have h := Transition.Crossing.Gaussian_absolute
  have he : (∫ x : ℝ, |1 / Real.sqrt 3 * x| ∂gaussianReal 0 1) =
      (1 / Real.sqrt 3) * mStar 0 := by
    have hpt (x : ℝ) : |1 / Real.sqrt 3 * x| = (1 / Real.sqrt 3) * (|x| * Real.exp (-0 * |x|)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
      simp
    simp_rw [hpt]
    rw [integral_const_mul]
    rfl
  simp only [he, Transition.bound, ↓reduceIte] at h
  linarith [show (1 / Real.sqrt 3) * mStar 0 / 2 = mStar 0 / (2 * Real.sqrt 3) by ring]

/-- Explicit value `m_*(0) = √(2/π)` (§15). -/
theorem mStar_zero_eq : mStar 0 = Real.sqrt (2 / Real.pi) := by
  have h := mStar_zero_div
  have hs3 : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hm : mStar 0 = 2 * Real.sqrt 3 / Real.sqrt (6 * Real.pi) := by
    rw [div_eq_iff hs3.ne'] at h
    linarith [show 1 / Real.sqrt (6 * Real.pi) * (2 * Real.sqrt 3) =
      2 * Real.sqrt 3 / Real.sqrt (6 * Real.pi) by ring]
  rw [hm]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * Real.pi),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
  field_simp
  ring

/-- Linear lower bound `m_*(t) ≥ m_*(0) - t` (§15). -/
theorem mStar_ge_sub {t : ℝ} (ht : 0 ≤ t) : mStar 0 - t ≤ mStar t := by
  have h0 : mStar 0 = ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
    simp [mStar]
  have h1 := gaussian_second_moment
  have hintL : Integrable (fun x : ℝ => |x| - t * x ^ 2) (gaussianReal 0 1) :=
    gaussian_abs_integrable.sub (gaussian_sq_integrable.const_mul t)
  have hle := integral_mono hintL (mStar_integrable ht) fun x => by
    have hexp := Real.add_one_le_exp (-t * |x|)
    have hm := mul_le_mul_of_nonneg_left hexp (abs_nonneg x)
    have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    dsimp only
    nlinarith
  rw [integral_sub gaussian_abs_integrable (gaussian_sq_integrable.const_mul t),
    integral_const_mul, ← h0, h1, mul_one] at hle
  exact hle

/-- The hypothesis `m_*(b / (2√3)) ≥ m_*(0) / 3` holds for all `0 ≤ b ≤ 1` (§15). -/
theorem mStar_cond_of_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)) := by
  let t := b / (2 * Real.sqrt 3)
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 / (2 * Real.sqrt 3) :=
    div_le_div_of_nonneg_right hb1 (by positivity)
  have hsub := mStar_ge_sub ht0
  have hbound : 1 / (2 * Real.sqrt 3) ≤ 2 / 3 * mStar 0 := by
    rw [mStar_zero_eq]
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [show (1 : ℝ) ^ 2 / (2 ^ 2 * 3) = 1 / 12 by norm_num,
      show (2 / 3 : ℝ) ^ 2 * (2 / Real.pi) = 8 / (9 * Real.pi) by ring,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) (by positivity)]
    linarith
  linarith

theorem initial_of_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Transition.initial b := by
  rcases hb0.eq_or_lt with rfl | hb
  · exact Or.inl rfl
  · exact Or.inr ⟨hb, mStar_cond_of_le_one hb0 hb1⟩

end InitialUnit
end Diagonal
