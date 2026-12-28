-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BlockLimitLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open ProbabilityTheory Matrix
namespace Diagonal.Envelope
open scoped Matrix.Norms.Frobenius

namespace BlockLimit
open Transition.Crossing
variable {n k : ℕ} {b : ℝ}

open scoped ENNReal

theorem norm_sq (M : Rect k n) : ‖M‖^2 = ∑ j, energy (M j) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [energy, Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem energy_bound (M : Rect k n) (t : V k) :
    energy (t ᵥ* M) ≤ energy t * ‖M‖^2 := by
  rw [norm_sq]
  unfold energy
  rw [Finset.sum_comm (f := fun i j => M i j ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun i => M i j)

theorem energy_cont : Continuous (energy (n := k)) := by unfold energy; fun_prop

theorem energy_integrable (M : Rect k n) :
    Integrable energy (law M : Measure (V k)) := by
  rw [law, ProbabilityMeasure.toMeasure_map, integrable_map_measure
    energy_cont.aestronglyMeasurable (sample_cont _).measurable.aemeasurable]
  have hi : IntegrableOn (energy ∘ sample M) (Q n) :=
    (energy_cont.comp (sample_cont M)).continuousOn.integrableOn_compact (Q_body n).1
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp
    (Q_body n).volume_pos).1.ne')

/-- The cube is isotropic after the factor √3. -/
theorem energy_integral (M : Rect k n) :
    (∫ y, energy y ∂(law M : Measure (V k))) = ‖M‖^2 := by
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map
    (sample_cont M).measurable.aemeasurable energy_cont.aestronglyMeasurable, int_μ, norm_sq]
  have he (x : V n) : cube n x • energy (sample M x) =
      ∑ j, 3 * (Match.lin (M j) x ^ 2 * cube n x) := by
    simp only [energy, sample, Pi.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change cube n x * (3 * Match.lin (M j) x ^ 2) = _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, Match.cube_second, energy]
    ring
  · intro j _
    exact (Match.cube_product_int (g := fun y => Match.lin (M j) y ^ 2)
      ((Match.lin_cont _).pow 2)).const_mul _

theorem mem_ball {y : V k} {R : ℝ} (hy : energy y ≤ R) :
    y ∈ Metric.closedBall (0 : V k) (Real.sqrt R) := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun j => y j^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hy

theorem law_tail (M : Rect k n) (R : ℝ) :
    (law M : Measure (V k)).real (Metric.closedBall 0 (Real.sqrt R))ᶜ * R ≤ ‖M‖^2 := by
  let S := (Metric.closedBall (0 : V k) (Real.sqrt R))ᶜ
  have hm : MeasurableSet S := measurableSet_closedBall.compl
  have h := integral_mono ((integrable_const R).indicator hm) (energy_integrable M) (by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact le_of_not_ge fun he => hx (mem_ball he)
    rw [indicator_of_notMem hx]
    unfold energy
    positivity)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, energy_integral] at h
  exact h

/-- Bounded Frobenius norm gives a tight sequence, uniformly in the
dimension of the underlying cube. -/
theorem compact_law {N : Dims} (M : ∀ i, Rect k (N i)) {K : ℝ}
    (hK : ∀ᶠ i in atTop, ‖M i‖ ≤ K) :
    ∃ (s : Dims) (P : ProbabilityMeasure (V k)), Goes s ∧
      Tendsto (fun i => law (M (s i))) atTop (𝓝 P) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun i => ‖M i‖) := ⟨K,hK⟩
  obtain ⟨C,hC⟩ := hb.bddAbove_range
  let p := fun i => law (M i)
  have ht : IsTightMeasureSet {x | ∃ ν ∈ range p, (ν : Measure (V k)) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hh : ε = ∞
    · exact ⟨∅,isCompact_empty,fun _ _ => by simp [hh]⟩
    have he := ENNReal.toReal_pos hε.ne' hh
    let R := 1 + C^2 / ε.toReal
    have hr : 0 < R := by unfold R; positivity
    refine ⟨Metric.closedBall 0 (Real.sqrt R),isCompact_closedBall _ _,?_⟩
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hh).mp
    apply le_of_mul_le_mul_right _ hr
    refine (law_tail _ R).trans ((pow_le_pow_left₀ (norm_nonneg _) (hC (mem_range_self i)) 2).trans ?_)
    unfold R
    rw [mul_add, mul_one, mul_div_cancel₀ _ he.ne']
    linarith
  have hc := isCompact_closure_of_isTightMeasureSet (S := range p) ht
  obtain ⟨P,_,s,hs,h⟩ := hc.tendsto_subseq (x := p) (fun i => subset_closure (mem_range_self i))
  exact ⟨s,P,hs.tendsto_atTop,h⟩

end BlockLimit
end Diagonal.Envelope

