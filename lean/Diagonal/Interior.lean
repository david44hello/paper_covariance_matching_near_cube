-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.Interior

variable {p b D M κ ℓ u v A : ℝ}

/-- Young's inequality for the error in the first moment. -/
theorem strips_cross_term (b v : ℝ) {e : ℝ} (he : |e| ≤ D) :
    2 * b * v * e ≤ b ^ 2 * D / 2 + 2 * D * v ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp he
  have hplus := mul_le_mul_of_nonneg_right hhi (sq_nonneg (b + 2 * v))
  have hminus := mul_le_mul_of_nonneg_right hlo (sq_nonneg (b - 2 * v))
  nlinarith only [hplus, hminus]

/-- Completing the square at `u = b * v` avoids division by the mass. -/
theorem strips_mean_error (hp : 0 ≤ p)
    (hmean : |M * b * v - 2 * p * u| ≤ D) :
    M * b ^ 2 * v ^ 2 - 2 * p * u ^ 2 ≤
      b ^ 2 * D / 2 + ((2 * p - M) * b ^ 2 + 2 * D) * v ^ 2 := by
  have hcross := strips_cross_term b v hmean
  have hsq := mul_nonneg hp (sq_nonneg (u - b * v))
  nlinarith only [hcross, hsq]

/-- The coefficient of the squared conditional mean is at most `18 p² b²`. -/
theorem strips_error_coeff (hb : 1 / 4 ≤ b ^ 2)
    (hD : D ≤ 2 * p ^ 2) (hgap : 2 * p - M ≤ 2 * p ^ 2) :
    (2 * p - M) * b ^ 2 + 2 * D ≤ 18 * p ^ 2 * b ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right hgap (sq_nonneg b)
  have hbp := mul_le_mul_of_nonneg_right hb (sq_nonneg p)
  nlinarith only [hm, hD, hbp]

/-- Absorb the quadratic mean error using the scalar variance deficit. -/
theorem strips_error_absorb (hp : 0 ≤ p) (hb : 1 / 4 ≤ b ^ 2)
    (hD : D ≤ 2 * p ^ 2) (hgap : 2 * p - M ≤ 2 * p ^ 2)
    (hsmall : p ≤ κ / 108) (hℓ : κ * v ^ 2 ≤ ℓ) :
    ((2 * p - M) * b ^ 2 + 2 * D) * v ^ 2 ≤
      p * b ^ 2 * ℓ / 6 := by
  have hκp : 108 * p ≤ κ := by linarith only [hsmall]
  have hv : 108 * p * v ^ 2 ≤ ℓ :=
    (mul_le_mul_of_nonneg_right hκp (sq_nonneg v)).trans hℓ
  have hcoeff := mul_le_mul_of_nonneg_right
    (strips_error_coeff hb hD hgap) (sq_nonneg v)
  have hbudget := mul_le_mul_of_nonneg_left hv (mul_nonneg hp (sq_nonneg b))
  nlinarith only [hcoeff, hbudget]

/-- Quantitative form of §9, equation `eq:stripsloss`, for any `b ≥ 1/2`.
The upper mass bound `M ≤ 2p` is unnecessary for this estimate. -/
theorem strips_loss_of_half_le (hp : 0 ≤ p) (hb : 1 / 2 ≤ b)
    (hD₀ : 0 ≤ D) (hD : D ≤ 2 * p ^ 2)
    (hM : p ≤ M) (hgap : 2 * p - M ≤ 2 * p ^ 2)
    (hκ : 0 < κ) (hsmall : p ≤ κ / 108)
    (hℓ : κ * v ^ 2 ≤ ℓ)
    (hmean : |M * b * v - 2 * p * u| ≤ D)
    (hA : M * b ^ 2 * ℓ / 3 + (2 * b ^ 2 / 3) * D -
      M * b ^ 2 * v ^ 2 + 2 * p * u ^ 2 ≤ A) :
    (1 / 24 : ℝ) * (D + p * ℓ) ≤ A := by
  have hb₂ : 1 / 4 ≤ b ^ 2 := by
    nlinarith only [hb, sq_nonneg (b - 1 / 2)]
  have hℓ₀ : 0 ≤ ℓ :=
    (mul_nonneg hκ.le (sq_nonneg v)).trans hℓ
  have hmass := mul_le_mul_of_nonneg_right hM
    (mul_nonneg (sq_nonneg b) hℓ₀)
  have hcost := strips_mean_error hp hmean
  have herr := strips_error_absorb hp hb₂ hD hgap hsmall hℓ
  have hlower : b ^ 2 * (D + p * ℓ) / 6 ≤ A := by
    nlinarith only [hA, hcost, herr, hmass]
  have hscale := mul_le_mul_of_nonneg_right hb₂
    (add_nonneg hD₀ (mul_nonneg hp hℓ₀))
  nlinarith only [hlower, hscale]

theorem strips_loss_constants_pos (hκ : 0 < κ) :
    (0 : ℝ) < 1 / 24 ∧ 0 < min (3 / 4 : ℝ) (κ / 108) := by
  exact ⟨by norm_num, lt_min (by norm_num) (by positivity)⟩

/-- Equation `eq:stripsloss` with the manuscript's radius, constant `1/24`,
and explicit small-volume threshold `min (3/4) (κ/108)`. -/
theorem strips_loss (hκ : 0 < κ) (hp : 0 < p)
    (hsmall : p ≤ min (3 / 4) (κ / 108))
    (hD : D ∈ Icc 0 (2 * p ^ 2))
    (hM : M ∈ Icc p (2 * p))
    (hgap : 2 * p - M ≤ 2 * p ^ 2)
    (hℓ : κ * v ^ 2 ≤ ℓ)
    (hmean : |M * (1 - radius p) * v - 2 * p * u| ≤ D)
    (hA : M * (1 - radius p) ^ 2 * ℓ / 3 +
      (2 * (1 - radius p) ^ 2 / 3) * D -
      M * (1 - radius p) ^ 2 * v ^ 2 + 2 * p * u ^ 2 ≤ A) :
    (1 / 24 : ℝ) * (D + p * ℓ) ≤ A := by
  obtain ⟨hp₃, hpκ⟩ := le_min_iff.mp hsmall
  have hb : 1 / 2 ≤ 1 - radius p := by
    rw [radius, sub_sub_cancel]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hp₃]
  exact strips_loss_of_half_le hp.le hb hD.1 hD.2 hM.1 hgap
    hκ hpκ hℓ hmean hA

end Diagonal.Interior
