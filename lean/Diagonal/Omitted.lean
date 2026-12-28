-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Transition
public import Diagonal.RigidityMoment
public import Diagonal.Imported.LogConcaveEntropy278.Density

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open LogConcaveEntropy278 (densityMeasure)
variable {n : ℕ} {f : Density n}

theorem omitted_nonneg (f : Density n) (x : V n) : 0 ≤ omitted f x :=
  div_nonneg (le_max_right _ _) (tv_nonneg _ _)

theorem omitted_int (hf : IsLaw f) : Integrable (omitted f) :=
  (((cube_isLaw n).integrable.sub hf.integrable).pos_part).div_const _

theorem omitted_mass (hf : IsLaw f) (hp : 0 < tv f (cube n)) : (∫ x, omitted f x) = 1 := by
  have h : (fun x => max (cube n x - f x) 0) =
      fun x => cube n x - min (f x) (cube n x) := by
    ext x
    rcases le_total (f x) (cube n x) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  have hg := cube_isLaw n
  simp only [omitted, integral_div]
  have hm : Integrable (fun x => min (f x) (cube n x)) := hf.integrable.inf hg.integrable
  rw [h, integral_sub hg.integrable hm, hg.mass,
    ← tv_overlap hf hg, div_self hp.ne']

def omittedLaw (f : Density n) := densityMeasure volume (omitted f)

theorem omitted_prob (hf : IsLaw f) (hp : 0 < tv f (cube n)) :
    IsProbabilityMeasure (omittedLaw f) := by
  constructor
  rw [omittedLaw, densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (omitted_int hf)
      (ae_of_all _ (omitted_nonneg f)), omitted_mass hf hp, ENNReal.ofReal_one]

theorem omitted_integral (hf : IsLaw f) (g : V n → ℝ) :
    (∫ x, g x ∂omittedLaw f) = ∫ x, g x * omitted f x := by
  rw [omittedLaw, densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (omitted_int hf).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (omitted_nonneg f x), smul_eq_mul, mul_comm])

theorem omitted_event (hf : IsLaw f) {S : Set (V n)} (hS : MeasurableSet S) :
    (omittedLaw f).real S = ∫ x in S, omitted f x := by
  rw [Measure.real_def, omittedLaw, densityMeasure, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (omitted_int hf).integrableOn
      (ae_of_all _ (omitted_nonneg f)), ENNReal.toReal_ofReal
        (integral_nonneg (omitted_nonneg f))]

theorem proj_continuous (f : Density n) (u : V n) : Continuous (normalizedProj f u) := by
  unfold normalizedProj
  fun_prop

theorem omitted_test (hf : IsLaw f) {g : V n → ℝ} (hg : Continuous g) :
    Integrable g (omittedLaw f) := by
  rw [omittedLaw, densityMeasure, integrable_withDensity_iff_integrable_smul₀'
    (omitted_int hf).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (omitted_nonneg _ _), smul_eq_mul]
  let c := (volume.real (Q n))⁻¹ / tv f (cube n)
  have hi : IntegrableOn (fun x => c * |g x|) (Q n) :=
    (continuous_const.mul hg.abs).continuousOn.integrableOn_compact (Q_body n).1
  refine ((integrable_indicator_iff (Q_body n).1.measurableSet).mpr hi).mono'
    ((omitted_int hf).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (omitted_nonneg f x)]
  by_cases hx : x ∈ Q n
  · rw [indicator_of_mem hx]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ (tv_nonneg _ _)
    rw [cube, uniform, indicator_of_mem hx]
    exact max_le (sub_le_self _ (hf.nonneg x)) (inv_nonneg.mpr measureReal_nonneg)
  · rw [indicator_of_notMem hx, omitted, cube_off_Q x hx, max_eq_right (by linarith [hf.nonneg x]),
      zero_div, zero_mul]

def upperExcess (f : Density n) (u : V n) : ℝ :=
  ∫ x, max (normalizedProj f u x ^ 2 - 1) 0 ∂omittedLaw f

def missingSecond (f : Density n) (u : V n) : ℝ :=
  ∫ x, normalizedProj f u x ^ 2 ∂omittedLaw f

/-- Vanishing mean overshoot converts the normalized second-moment criterion
to convergence in probability even when the ambient dimension varies. -/
theorem concentration_iff {f : Family} {u : ∀ n, V n}
    (hg : ∀ᶠ n in atTop, IsLaw (f n) ∧ 0 < eta f n)
    (hexcess : Tendsto (fun n => upperExcess (f n) (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => missingSecond (f n) (u n)) atTop (𝓝 1) ↔ concentrated f u := by
  have hm := RigidityMoment.tendsto_integral_sq_iff
    (fun n => omittedLaw (f n)) (hg.mono fun n hn => omitted_prob hn.1 hn.2)
    (fun n => normalizedProj (f n) (u n))
    (fun _ _ => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (hg.mono fun n hn => omitted_test hn.1 ((proj_continuous _ _).pow 2)) hexcess
  refine hm.trans ?_
  unfold concentrated
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro _
  exact tendsto_congr' (hg.mono fun n hn => omitted_event hn.1
    (measurableSet_lt measurable_const
      (((proj_continuous _ _).sub continuous_const).abs.measurable)))

end Transition
end Diagonal
