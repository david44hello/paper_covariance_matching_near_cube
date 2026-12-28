-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

open scoped Topology

namespace Diagonal.RigidityMoment

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {D : α → ℝ}

/-- Markov's inequality applied to the absolute deviation of the square. -/
theorem mul_measureReal_le (hD : ∀ x, 0 ≤ D x)
    (hi : Integrable (fun x => D x ^ 2) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * μ.real {x | |D x - 1| > ε} ≤
      2 * (∫ x, max (D x ^ 2 - 1) 0 ∂μ) - ((∫ x, D x ^ 2 ∂μ) - 1) := by
  have h : Integrable (fun x => D x ^ 2 - 1) μ :=
    hi.sub (integrable_const (1 : ℝ))
  have hdom (x : α) :
      |D x - 1| ≤ 2 * max (D x ^ 2 - 1) 0 - (D x ^ 2 - 1) := by
    calc
      |D x - 1| ≤ |D x ^ 2 - 1| := by
        rw [show D x ^ 2 - 1 = (D x - 1) * (D x + 1) by ring, abs_mul]
        apply le_mul_of_one_le_right (abs_nonneg _)
        exact (le_add_of_nonneg_left (hD x)).trans (le_abs_self _)
      _ ≤ _ := by
        apply abs_le.mpr
        constructor <;>
          linarith only [le_max_left (D x ^ 2 - 1) 0, le_max_right (D x ^ 2 - 1) 0]
  calc
    _ ≤ ε * μ.real {x | ε ≤ 2 * max (D x ^ 2 - 1) 0 - (D x ^ 2 - 1)} := by
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hε
      intro x hx
      exact (show ε < |D x - 1| from hx).le.trans (hdom x)
    _ ≤ ∫ x, 2 * max (D x ^ 2 - 1) 0 - (D x ^ 2 - 1) ∂μ :=
      mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => (abs_nonneg _).trans (hdom x))
        ((h.pos_part.const_mul 2).sub h) ε
    _ = _ := by
      rw [integral_sub (h.pos_part.const_mul 2) h, integral_const_mul,
        integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]

/-- A measurable cover of the exceptional set suffices for the lower bound. -/
theorem integral_sq_lower (hi : Integrable (fun x => D x ^ 2) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * ε ≤ (∫ x, D x ^ 2 ∂μ) + μ.real {x | |D x - 1| > ε} := by
  let s : Set α := {x | |D x - 1| > ε}
  have hs := measurableSet_toMeasurable μ s
  have hI : Integrable ((toMeasurable μ s).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hμ : μ.real (toMeasurable μ s) = μ.real s := by
    simp only [Measure.real, measure_toMeasurable]
  calc
    _ = ∫ _ : α, 1 - 2 * ε ∂μ := by simp
    _ ≤ ∫ x, D x ^ 2 + (toMeasurable μ s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
      apply integral_mono (integrable_const (1 - 2 * ε)) (hi.add hI)
      intro x
      change 1 - 2 * ε ≤ D x ^ 2 + (toMeasurable μ s).indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ toMeasurable μ s
      · rw [indicator_of_mem hx]
        linarith only [hε, sq_nonneg (D x)]
      · rw [indicator_of_notMem hx, add_zero]
        have hx' : |D x - 1| ≤ ε := by
          apply le_of_not_gt
          intro h
          exact hx (subset_toMeasurable μ s h)
        nlinarith only [(abs_le.mp hx').1, sq_nonneg (D x - 1)]
    _ = _ := by
      rw [integral_add hi hI, integral_indicator_const _ hs, smul_eq_mul, mul_one, hμ]

end

/-- Proposition 15.2, the equivalence between the second moment condition
and convergence in probability under vanishing upper excess. -/
theorem tendsto_integral_sq_iff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (D : ∀ n, Ω n → ℝ)
    (hD : ∀ n x, 0 ≤ D n x)
    (hi : ∀ᶠ n in atTop, Integrable (fun x => D n x ^ 2) (μ n))
    (hplus : Tendsto (fun n => ∫ x, max (D n x ^ 2 - 1) 0 ∂(μ n))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, D n x ^ 2 ∂(μ n)) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (μ n).real {x | |D n x - 1| > ε}) atTop (𝓝 0) := by
  constructor
  · intro hm ε hε
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have ht := ((hplus.const_mul 2).sub (hm.sub hone)).div_const ε
    simp only [mul_zero, sub_self, zero_div] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
    filter_upwards [hμ, hi] with n hmn hin
    let := hmn
    rw [le_div_iff₀ hε, mul_comm]
    exact mul_measureReal_le (hD n) hin hε.le
  · intro hp
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      have hδ : 0 < (1 - a) / 3 := by linarith
      filter_upwards [(tendsto_order.mp (hp _ hδ)).2 _ hδ, hμ, hi] with n hn hmn hin
      let := hmn
      have hl := integral_sq_lower hin hδ.le
      linarith only [hn, hl]
    · intro b hb
      have hδ : 0 < (b - 1) / 2 := by linarith
      filter_upwards [(tendsto_order.mp hplus).2 _ hδ, hμ, hi] with n hn hmn hin
      let := hmn
      have hu := mul_measureReal_le (hD n) hin (le_refl (0 : ℝ))
      rw [zero_mul] at hu
      linarith only [hn, hu]

end Diagonal.RigidityMoment
