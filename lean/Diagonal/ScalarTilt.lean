-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.Scalar

variable {f g : ℝ → ℝ} {a b : ℝ}

/-- Integrability of the density and its raw second moment implies
integrability of its first moment. -/
theorem integrable_firstMoment (hf : Integrable f)
    (hf₂ : Integrable (fun x => x ^ 2 * f x)) :
    Integrable (fun x => x * f x) := by
  refine (hf₂.abs.add hf.abs).mono'
    (continuous_id.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖x * f x‖ ≤ |x ^ 2 * f x| + |f x|
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
  have hx : |x| ≤ x ^ 2 + 1 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
  simpa only [add_mul, one_mul] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))

/-- Expansion of the integral against the monic quadratic with roots
`a` and `b`. -/
theorem integral_monicQuadratic_mul (a b : ℝ) (hf : Integrable f)
    (hf₂ : Integrable (fun x => x ^ 2 * f x)) :
    Integrable (fun x => (x - a) * (x - b) * f x) ∧
    (∫ x, (x - a) * (x - b) * f x) =
      (∫ x, x ^ 2 * f x) - (a + b) * (∫ x, x * f x) +
        a * b * (∫ x, f x) := by
  have h₁ := (integrable_firstMoment hf hf₂).const_mul (a + b)
  have h₀ := hf.const_mul (a * b)
  have he : (fun x => (x - a) * (x - b) * f x) =
      fun x => x ^ 2 * f x - (a + b) * (x * f x) + a * b * f x := by
    funext x
    ring
  rw [he]
  refine ⟨(hf₂.sub h₁).add h₀, ?_⟩
  rw [integral_add (hf₂.sub' h₁) h₀, integral_sub hf₂ h₁,
    integral_const_mul, integral_const_mul]

/-- The quadratic comparison in Lemma 2.1. Equal mass and first moment
cancel the affine terms. Equality of second moments forces equality
almost everywhere, since the quadratic has only two possible zeros. -/
theorem secondMoment_le_and_eq_iff_of_interval_ae
    (hab : a ≤ b) (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable (fun x => x ^ 2 * f x))
    (hg₂ : Integrable (fun x => x ^ 2 * g x))
    (hmass : (∫ x, f x) = ∫ x, g x)
    (hmean : (∫ x, x * f x) = ∫ x, x * g x)
    (hin : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ f x - g x)
    (hout : ∀ᵐ x ∂volume, x ∉ Icc a b → f x - g x ≤ 0) :
    (∫ x, x ^ 2 * f x) ≤ (∫ x, x ^ 2 * g x) ∧
    ((∫ x, x ^ 2 * f x) = (∫ x, x ^ 2 * g x) ↔ f =ᵐ[volume] g) := by
  obtain ⟨hfi, hfe⟩ := integral_monicQuadratic_mul a b hf hf₂
  obtain ⟨hgi, hge⟩ := integral_monicQuadratic_mul a b hg hg₂
  let D : ℝ → ℝ := fun x =>
    (x - a) * (x - b) * g x - (x - a) * (x - b) * f x
  have hD : Integrable D := hgi.sub hfi
  have hgap : (∫ x, D x) = (∫ x, x ^ 2 * g x) - (∫ x, x ^ 2 * f x) := by
    dsimp only [D]
    rw [integral_sub hgi hfi, hge, hfe, hmass, hmean]
    ring
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ D x := by
    filter_upwards [hin, hout] with x hi ho
    dsimp only [D]
    apply sub_nonneg.mpr
    by_cases hx : x ∈ Icc a b
    · have hq : (x - a) * (x - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)
      exact mul_le_mul_of_nonpos_left (sub_nonneg.mp (hi hx)) hq
    · apply mul_le_mul_of_nonneg_left (sub_nonpos.mp (ho hx))
      rcases lt_or_ge x a with hxa | hax
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr hxa.le) (sub_nonpos.mpr (hxa.le.trans hab))
      · have hbx : b < x := lt_of_not_ge fun hxb => hx ⟨hax, hxb⟩
        exact mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hbx.le)
  constructor
  · apply sub_nonneg.mp
    rw [← hgap]
    exact integral_nonneg_of_ae hnonneg
  constructor
  · intro heq
    have hz : D =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hD).mp (by
        rw [hgap, heq, sub_self])
    have hne (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
      have hc : volume ({c} : Set ℝ) = 0 := measure_singleton c
      simpa only [Set.mem_singleton_iff] using
        (measure_eq_zero_iff_ae_notMem.mp hc)
    filter_upwards [hz, hne a, hne b] with x hx hxa hxb
    have hq : (x - a) * (x - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hxb)
    change (x - a) * (x - b) * g x - (x - a) * (x - b) * f x = 0 at hx
    exact (mul_left_cancel₀ hq (sub_eq_zero.mp hx)).symm
  · intro heq
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    exact congrArg (fun t : ℝ => x ^ 2 * t) hx

section Pointwise

variable (hab : a ≤ b) (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable (fun x => x ^ 2 * f x))
    (hg₂ : Integrable (fun x => x ^ 2 * g x))
    (hmass : (∫ x, f x) = ∫ x, g x)
    (hmean : (∫ x, x * f x) = ∫ x, x * g x)
    (hin : ∀ x ∈ Icc a b, 0 ≤ f x - g x)
    (hout : ∀ x ∉ Icc a b, f x - g x ≤ 0)

include hab hf hg hf₂ hg₂ hmass hmean hin hout

/-- Second moment comparison under the pointwise interval sign condition. -/
theorem secondMoment_le_of_interval :
    (∫ x, x ^ 2 * f x) ≤ (∫ x, x ^ 2 * g x) :=
  (secondMoment_le_and_eq_iff_of_interval_ae hab hf hg hf₂ hg₂ hmass hmean
    (Eventually.of_forall hin) (Eventually.of_forall hout)).1

/-- The comparison is strict unless the densities agree almost everywhere. -/
theorem secondMoment_lt_of_interval (hne : ¬ (f =ᵐ[volume] g)) :
    (∫ x, x ^ 2 * f x) < (∫ x, x ^ 2 * g x) := by
  obtain ⟨hle, heq⟩ := secondMoment_le_and_eq_iff_of_interval_ae
    hab hf hg hf₂ hg₂ hmass hmean
    (Eventually.of_forall hin) (Eventually.of_forall hout)
  exact lt_of_le_of_ne hle (fun h => hne (heq.mp h))

end Pointwise

end Diagonal.Scalar
