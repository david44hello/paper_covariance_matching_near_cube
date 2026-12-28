-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.VarianceIntegral


/-- The exponential moments on the positive half-line. -/
lemma integral_pow_exp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-(a * t))) =
      (1 / a) ^ (n + 1) * (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < (n : ℝ) + 1 by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial] at h
  rw [← Real.rpow_natCast (1 / a) (n + 1), Nat.cast_add, Nat.cast_one]
  exact h

/-- Integrate the excess quadratic weight against one exponential tail. -/
lemma integral_excess_exp (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0,
      (2 * r * t + t ^ 2) * (3 * Real.exp (-(a * t)))) =
      6 * (1 / a) ^ 2 * (r + 1 / a) := by
  have h₁ : (∫ t : ℝ in Ioi 0, t * Real.exp (-(a * t))) =
      (1 / a) ^ 2 := by
    simpa using integral_pow_exp ha 1
  have h₂ : (∫ t : ℝ in Ioi 0, t ^ 2 * Real.exp (-(a * t))) =
      (1 / a) ^ 3 * 2 := by
    simpa using integral_pow_exp ha 2
  have hi₁ : Integrable (fun t : ℝ => t * Real.exp (-(a * t)))
      (volume.restrict (Ioi 0)) :=
    Integrable.of_integral_ne_zero (by rw [h₁]; positivity)
  have hi₂ : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(a * t)))
      (volume.restrict (Ioi 0)) :=
    Integrable.of_integral_ne_zero (by rw [h₂]; positivity)
  have he (t : ℝ) :
      (2 * r * t + t ^ 2) * (3 * Real.exp (-(a * t))) =
        (6 * r) * (t * Real.exp (-(a * t))) +
          3 * (t ^ 2 * Real.exp (-(a * t))) := by
    ring
  simp_rw [he]
  rw [integral_add (hi₁.const_mul (6 * r)) (hi₂.const_mul 3),
    integral_const_mul (6 * r), integral_const_mul (3 : ℝ), h₁, h₂]
  ring

/-- Translate the two exterior half-lines to the positive half-line.
The indicator retains the strict inequality at both endpoints. -/
lemma integral_abs_sub {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) :
    (∫ w : ℝ in {w | r < |w|}, g (|w| - r)) =
      2 * ∫ t : ℝ in Ioi 0, g t := by
  let F := (Ioi (0 : ℝ)).indicator g
  have hs : MeasurableSet {w : ℝ | r < |w|} :=
    measurableSet_lt measurable_const measurable_id.abs
  have hz : ∀ x : ℝ, x ∉ Ioi (0 : ℝ) → F (x - r) = 0 := by
    intro x hx
    have hx' : x ≤ 0 := le_of_not_gt (show ¬ 0 < x from hx)
    exact indicator_of_notMem
      (show x - r ∉ Ioi (0 : ℝ) from
        not_lt.mpr (sub_nonpos.mpr (hx'.trans hr))) g
  calc
    _ = ∫ w : ℝ, F (|w| - r) := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : r < |w| <;> simp [F, indicator, sub_pos, hw]
    _ = 2 * ∫ x : ℝ in Ioi 0, F (x - r) :=
      integral_comp_abs (f := fun x => F (x - r))
    _ = 2 * ∫ t : ℝ in Ioi 0, g t := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
        integral_sub_right_eq_self F r]
      unfold F
      rw [integral_indicator measurableSet_Ioi]

/-- The two exponential bounds imply integrability of the weighted tail
and an explicit estimate before imposing the upper bound on the scale. -/
theorem two_sided_exp {q : ℝ → ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hn : ∀ w, 0 ≤ q w) (hq : Integrable q)
    (hpos : ∀ t : ℝ, 0 < t →
      q (r + t) ≤ 3 * Real.exp (-(a * t)))
    (hneg : ∀ t : ℝ, 0 < t →
      q (-r - t) ≤ 3 * Real.exp (-(a * t))) :
    IntegrableOn (fun w : ℝ => (w ^ 2 - r ^ 2) * q w)
      {w | r < |w|} ∧
    (∫ w : ℝ in {w | r < |w|}, (w ^ 2 - r ^ 2) * q w) ≤
      12 * (1 / a) ^ 2 * (r + 1 / a) := by
  let g : ℝ → ℝ := fun t =>
    (2 * r * t + t ^ 2) * (3 * Real.exp (-(a * t)))
  have hs : MeasurableSet {w : ℝ | r < |w|} :=
    measurableSet_lt measurable_const measurable_id.abs
  have hm : (∫ w : ℝ in {w | r < |w|}, g (|w| - r)) =
      12 * (1 / a) ^ 2 * (r + 1 / a) := by
    rw [integral_abs_sub hr.le g]
    unfold g
    rw [integral_excess_exp r ha]
    ring
  have hg : IntegrableOn (fun w : ℝ => g (|w| - r))
      {w | r < |w|} := by
    apply Integrable.of_integral_ne_zero
    rw [hm]
    positivity
  have hdec (w : ℝ) (hw : r < |w|) :
      q w ≤ 3 * Real.exp (-(a * (|w| - r))) := by
    have ht : 0 < |w| - r := sub_pos.mpr hw
    rcases le_total 0 w with hw' | hw'
    · have h := hpos (|w| - r) ht
      have he : r + (|w| - r) = w := by
        rw [abs_of_nonneg hw']
        ring
      rw [he] at h
      exact h
    · have h := hneg (|w| - r) ht
      have he : -r - (|w| - r) = w := by
        rw [abs_of_nonpos hw']
        ring
      rw [he] at h
      exact h
  have hcomp (w : ℝ) (hw : r < |w|) :
      0 ≤ (w ^ 2 - r ^ 2) * q w ∧
      (w ^ 2 - r ^ 2) * q w ≤ g (|w| - r) := by
    have ht : 0 < |w| - r := sub_pos.mpr hw
    have he : w ^ 2 - r ^ 2 =
        2 * r * (|w| - r) + (|w| - r) ^ 2 := by
      rw [← sq_abs w]
      ring
    have hp : 0 ≤ 2 * r * (|w| - r) + (|w| - r) ^ 2 := by
      positivity
    rw [he]
    exact ⟨mul_nonneg hp (hn w),
      mul_le_mul_of_nonneg_left (hdec w hw) hp⟩
  have hi : IntegrableOn (fun w : ℝ => (w ^ 2 - r ^ 2) * q w)
      {w | r < |w|} := by
    have hc : Continuous (fun w : ℝ => w ^ 2 - r ^ 2) := by
      fun_prop
    refine hg.integrable.mono'
      (hc.aestronglyMeasurable.mul hq.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hs] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hcomp w hw).1]
    exact (hcomp w hw).2
  refine ⟨hi, ?_⟩
  exact (setIntegral_mono_on hi hg hs
    (fun w hw => (hcomp w hw).2)).trans_eq hm

/-- The constant in the integrated strip secant estimate. -/
def secantConstant (K : ℝ) : ℝ :=
  12 * (8 / Real.log 3) ^ 2 * (1 + (8 / Real.log 3) * K)

lemma secantConstant_pos {K : ℝ} (hK : 0 ≤ K) :
    0 < secantConstant K := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold secantConstant
  positivity

/-- Equation stripsecant of §9, obtained by integrating the two
pointwise secant estimates at scale B. -/
theorem strip_secant_integral {q : ℝ → ℝ} {r B K : ℝ}
    (hB : 0 < B) (hBr : B ≤ K * r) (hr : 0 < r)
    (hn : ∀ w, 0 ≤ q w) (hq : Integrable q)
    (hpos : ∀ t : ℝ, 0 < t →
      q (r + t) ≤ 3 * Real.exp (-(Real.log 3 / 8) * t / B))
    (hneg : ∀ t : ℝ, 0 < t →
      q (-r - t) ≤ 3 * Real.exp (-(Real.log 3 / 8) * t / B)) :
    (∫ w : ℝ in {w | r < |w|}, (w ^ 2 - r ^ 2) * q w) ≤
      secantConstant K * r * B ^ 2 := by
  let a := Real.log 3 / 8 / B
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha : 0 < a := by
    unfold a
    positivity
  have he (t : ℝ) :
      -(Real.log 3 / 8) * t / B = -(a * t) := by
    unfold a
    simp only [div_eq_mul_inv]
    ring
  simp_rw [he] at hpos hneg
  have hinv : 1 / a = 8 / Real.log 3 * B := by
    unfold a
    rw [one_div_div, div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm B]
  refine (two_sided_exp hr ha hn hq hpos hneg).2.trans ?_
  rw [hinv]
  have hc : 0 ≤ 8 / Real.log 3 := by positivity
  calc
    _ ≤ 12 * (8 / Real.log 3 * B) ^ 2 *
        (r + 8 / Real.log 3 * (K * r)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBr hc))
        (by positivity)
    _ = secantConstant K * r * B ^ 2 := by
      unfold secantConstant
      ring

end Diagonal.VarianceIntegral
