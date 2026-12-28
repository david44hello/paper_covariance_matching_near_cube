-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BlockLimitSplit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open ProbabilityTheory Matrix
namespace Diagonal.Envelope
open scoped Matrix.Norms.Frobenius

namespace BlockLimit
open Transition.Crossing
variable {n k : ℕ} {b : ℝ}

def residual (B : Blocks n k) (M : Rect k n) (A : Sq k) : Rect k n :=
  M - A * B.Uᵀ

theorem residual_norm {B : Blocks n k} (h : ∀ j, (B.J j).Nonempty)
    (M : Rect k n) (A : Sq k) : ‖residual B M A‖ ≤ ‖M‖ + ‖A‖ := by
  have he : ‖A * B.Uᵀ‖^2 = ‖A‖^2 := by
    rw [norm_sq, norm_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    change energy (A j ᵥ* B.Uᵀ) = energy (A j)
    rw [vecMul_transpose, energy_U h]
  exact (norm_sub_le _ _).trans (add_le_add_right (by nlinarith [norm_nonneg A]) _)

theorem residual_test (B : Blocks n k) (M : Rect k n) (A : Sq k) (t : V k) :
    t ᵥ* residual B M A = t ᵥ* M - B.U *ᵥ (t ᵥ* A) := by
  rw [residual, vecMul_sub, ← vecMul_vecMul, vecMul_transpose]

theorem residual_energy {B : Blocks n k} (h : ∀ j, (B.J j).Nonempty)
    (M : Rect k n) (A : Sq k) (t : V k) :
    energy (t ᵥ* M) - energy (t ᵥ* residual B M A) =
      2 * ((t ᵥ* (M * B.U)) ⬝ᵥ (t ᵥ* A)) - energy (t ᵥ* A) := by
  have he (x y : V n) : energy x - energy (x-y) = 2 * (x ⬝ᵥ y) - energy y := by
    rw [energy_eq, energy_eq, energy_eq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm y x]
    ring
  rw [residual_test, he, energy_U h, dotProduct_mulVec, vecMul_vecMul]

variable {N : Dims} {B : ∀ i, Blocks (N i) k} {p : V k}

/-- Regression in law. Subtract the limiting block projection before
taking a subsequence. The residual need not itself be Gaussian. -/
theorem regression_law (hN : Goes N) (M : ∀ i, Rect k (N i)) (A : Sq k)
    (hp : ∀ j, 0 < p j) (h : Proportions B p)
    (hb : ∃ K : ℝ, ∀ᶠ i in atTop, ‖M i‖ ≤ K)
    (ha : Tendsto (fun i => M i * (B i).U) atTop (𝓝 A)) :
    ∃ (s : Dims) (P : ProbabilityMeasure (V k)), Goes s ∧
      Tendsto (fun i => law (M (s i))) atTop (𝓝 (mixture A P)) := by
  obtain ⟨K,hK⟩ := hb
  let R := fun i => residual (B i) (M i) A
  have hr : ∀ᶠ i in atTop, ‖R i‖ ≤ K + ‖A‖ := by
    filter_upwards [hK, blocks_nonempty hp h] with i hi hi'
    exact (residual_norm hi' _ _).trans (add_le_add_left hi _)
  obtain ⟨s,P,hs,hP⟩ := compact_law (N := N) R hr
  refine ⟨s,P,hs,split_law (N := N ∘ s) (fun i => M (s i)) (fun i => R (s i)) A hP
    ⟨K + ‖A‖,?_⟩ ?_ ?_⟩
  · filter_upwards [hs.eventually hK, hs.eventually hr] with i hi hi'
    exact ⟨hi.trans (le_add_of_nonneg_right (norm_nonneg _)),hi'⟩
  · intro t δ hδ
    obtain ⟨d,hd,hu⟩ := small_U hN hp h (t ᵥ* A)
    filter_upwards [hs.eventually (hd.eventually_lt_const hδ)] with i hi
    intro j
    simp only [R, residual_test, Pi.sub_apply, sub_sub_cancel]
    exact (hu _ _).trans_lt hi
  · intro t
    let f := fun T : Sq k => 2 * ((t ᵥ* T) ⬝ᵥ (t ᵥ* A)) - energy (t ᵥ* A)
    have hc : Continuous f := by unfold f vecMul dotProduct; fun_prop
    have he : f A = energy (t ᵥ* A) := by unfold f; rw [energy_eq]; ring
    have ht := ((hc.tendsto A).comp ha).comp hs
    rw [he] at ht
    refine ht.congr' ?_
    filter_upwards [hs.eventually (blocks_nonempty hp h)] with i hi
    exact (residual_energy hi (M (s i)) A t).symm

theorem projected_eq (b : ℝ) (B : Blocks n k) (M : Rect k n) :
    projectedMean b B M = ∫ y, kernel16 b B.propn y ∂(law M : Measure (V k)) := by
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map
    (sample_cont M).measurable.aemeasurable (kernel_continuous _ _).aestronglyMeasurable, int_μ]
  rfl

end BlockLimit

open BlockLimit in
/-- §16, upper bound. The limit is a Gaussian image plus independent noise. -/
theorem regression {b : ℝ} (hb : 0 ≤ b) : Regression b := by
  intro N hN k B p M A hp _ h hbound ha
  obtain ⟨s,P,hs,hP⟩ := regression_law hN M A hp h hbound ha
  refine ⟨s,P,hs,inferInstance,?_⟩
  have ht : Tendsto (fun i => (B (s i)).propn) atTop (𝓝 p) :=
    (tendsto_pi_nhds.mpr h).comp hs
  have hu := test_tendsto hb ht hP 1
  simp only [one_mulVec, mixture_integral hb] at hu
  simp_rw [projected_eq]
  exact hu

end Diagonal.Envelope
