-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Omitted

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition

/-- Layer cake in the variable D² − 1. The explicit 2/L bound is uniform
in the dimension and in the direction. -/
theorem excess_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℝ}
    (hn : ∀ x, 0 ≤ D x) (hi : Integrable (fun x => D x ^ 2) μ)
    {L : ℝ} (hL : 0 < L)
    (ht : ∀ r : ℝ, 1 < r → μ.real {x | r < D x} ≤ 2 * Real.exp ((1 - r^2) * L)) :
    (∫ x, max (D x ^ 2 - 1) 0 ∂μ) ≤ 2 / L := by
  let g := fun x => max (D x ^ 2 - 1) 0
  let tail := fun t => μ.real {x | t < g x}
  have hg : Integrable g μ := (hi.sub (integrable_const (1:ℝ))).pos_part
  have hbound (t : ℝ) (h : 0 < t) : tail t ≤ 2 * Real.exp (-L * t) := by
    have ht1 : 1 < Real.sqrt (t + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
    have hs : {x | t < g x} ⊆ {x | Real.sqrt (t+1) < D x} := by
      intro x hx
      have ht' : t < D x ^ 2 - 1 :=
        (lt_max_iff.mp hx).resolve_right (not_lt.mpr h.le)
      change Real.sqrt (t+1) < D x
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (hn x)).mp
      rw [Real.sq_sqrt (by linarith : 0 ≤ t + 1)]
      linarith
    have htail := (measureReal_mono hs).trans (ht _ ht1)
    rwa [Real.sq_sqrt (by linarith : 0 ≤ t+1), show (1-(t+1))*L = -L*t by ring] at htail
  have hm : Measurable tail := by
    unfold tail Measure.real
    apply Measurable.ennreal_toReal
    exact Antitone.measurable (fun _ _ hst => measure_mono (fun _ h => lt_of_le_of_lt hst h))
  have he : IntegrableOn (fun t => 2 * Real.exp (-L * t)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) 0).const_mul _
  have ht' : IntegrableOn tail (Ioi (0:ℝ)) := by
    refine he.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tail t from measureReal_nonneg)]
    exact hbound _ h
  rw [hg.integral_eq_integral_meas_lt (ae_of_all _ fun _ => le_max_right _ _)]
  refine (setIntegral_mono_on ht' he measurableSet_Ioi hbound).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hL), mul_zero, Real.exp_zero]
  ring

def subgaussianTail {n : ℕ} (f : Density n) (u : V n) : Prop :=
  ∀ r : ℝ, 1 < r →
    (omittedLaw f).real {x | r < normalizedProj f u x} ≤
      2 * Real.exp ((1 - r ^ 2) * Real.log (1 / tv f (cube n)))

theorem overshoot {f : Family} {u : ∀ n, V n}
    (hg : ∀ᶠ n in atTop, IsLaw (f n) ∧ 0 < eta f n)
    (ht : ∀ᶠ n in atTop, subgaussianTail (f n) (u n))
    (hlim : Tendsto (eta f) atTop (𝓝 0)) :
    Tendsto (fun n => upperExcess (f n) (u n)) atTop (𝓝 0) := by
  have hpos : Tendsto (eta f) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hg.mono fun _ hn => hn.2⟩
  have hL : Tendsto (fun n => Real.log (1 / eta f n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hpos)
  have hR : Tendsto (fun n => 2 / Real.log (1 / eta f n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using! hL.inv_tendsto_atTop.const_mul (2:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    integral_nonneg fun x => le_max_right _ _) ?_ hR
  filter_upwards [hg,ht,hL.eventually (eventually_gt_atTop 0)] with n h hn hL'
  let := omitted_prob h.1 h.2
  exact excess_tail_bound (fun _ => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (omitted_test h.1 ((proj_continuous _ _).pow 2)) hL' hn

end Transition
end Diagonal
