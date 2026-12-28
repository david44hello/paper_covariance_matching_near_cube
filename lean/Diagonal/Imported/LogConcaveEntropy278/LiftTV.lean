-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Imported.LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace LogConcaveEntropy278

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Total variation distance of two densities with respect to a common measure. -/
def tv (μ : Measure X) (f g : X → ℝ) : ℝ := (∫ x, |f x - g x| ∂μ) / 2

section Distance

variable {f g a : X → ℝ}

/-- For densities of mass one, the distance is the complement of the overlap. -/
theorem tv_eq_one_sub_integral_min (hf : (∫ x, f x ∂μ) = 1) (hg : (∫ x, g x ∂μ) = 1) :
    tv μ f g = 1 - ∫ x, min (f x) (g x) ∂μ := by
  have fi : Integrable f μ := Integrable.of_integral_ne_zero (hf ▸ one_ne_zero)
  have gi : Integrable g μ := Integrable.of_integral_ne_zero (hg ▸ one_ne_zero)
  have mi : Integrable (fun x => min (f x) (g x)) μ := fi.inf gi
  have he : (fun x => |f x - g x|) = fun x => f x + g x - 2 * min (f x) (g x) := by
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have si : Integrable (fun x => f x + g x) μ := fi.add gi
  rw [tv, he, integral_sub si (mi.const_mul _), integral_add fi gi,
    integral_const_mul, hf, hg]
  ring

end Distance

end LogConcaveEntropy278
