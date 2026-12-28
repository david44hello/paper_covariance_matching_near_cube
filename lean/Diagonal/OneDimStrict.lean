-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimTilt
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real
variable {t : ℝ}

/-- The manuscript's explicit tilt variance for t ≠ 0. -/
lemma tilt_variance_eq (ht : t ≠ 0) :
    (∫ x, x^2 * tilt t x) - (∫ x, x * tilt t x)^2 = 1/t^2 - 1/sinh t ^ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := endpoint t
  have hm := M_pos t
  have he : t^2 * (R t * M t - L t ^ 2) = M t ^ 2 - 4 := by
    linear_combination (t*M t+2*sinh t)*h₁ - (t*L t+M t+2*cosh t)*h₂ -
      (t*M t)*h₃ - 4*cosh_sq_sub_sinh_sq t
  rw [tilt_mean,tilt_second,show sinh t = t*M t/2 by linarith only [h₁]]
  field_simp
  linarith only [he]

lemma tilt_variance_lt (ht : t ≠ 0) :
    (∫ x, x^2 * tilt t x) - (∫ x, x * tilt t x)^2 < 1/3 := by
  have hv := tilt_variance t
  have hn : (∫ x, x * tilt t x) ≠ 0 := by
    rw [tilt_mean]
    intro h
    have hl := (div_eq_zero_iff.mp h).resolve_right (M_pos t).ne'
    have hr : M t = R t := sub_eq_zero.mp
      ((mul_eq_zero.mp ((endpoint t).2.2.trans (by rw [hl,mul_zero]))).resolve_left ht)
    rw [tilt_mean,tilt_second,h,← hr,div_self (M_pos t).ne'] at hv
    norm_num at hv
  linarith only [hv, sq_pos_of_ne_zero hn]

/-- The strict inequality used for the series comparison in §2. -/
lemma sinh_sq_lt (ht : t ≠ 0) (ht' : t^2 < 3) :
    sinh t ^ 2 < t^2 / (1 - t^2/3) := by
  have hs : sinh t ≠ 0 := by
    intro hz
    have he := (endpoint t).1
    rw [hz,mul_zero] at he
    exact mul_ne_zero ht (M_pos t).ne' he
  have hv := tilt_variance_lt ht
  rw [tilt_variance_eq ht] at hv
  rw [lt_div_iff₀ (by linarith : 0 < 1 - t^2/3)]
  have ht2 := sq_pos_of_ne_zero ht
  have hs2 := sq_pos_of_ne_zero hs
  field_simp at hv
  rw [div_lt_iff₀ (mul_pos ht2 hs2)] at hv
  linarith only [hv]

end Diagonal.OneDim
