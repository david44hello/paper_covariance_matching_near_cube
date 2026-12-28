-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.PairEstimates

/-- The normalized variance deficit controls the standard deviation deficit. -/
theorem sd_deficit_le {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 / Real.sqrt 3) :
    1 / Real.sqrt 3 - σ ≤ 1 - 3 * σ ^ 2 := by
  have hr : (1 / Real.sqrt 3) ^ 2 = (1 : ℝ) / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hl : (1 : ℝ) / 3 ≤ 1 / Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (hσ.trans hσ')).mp
    rw [hr]
    norm_num
  have hf : 0 ≤ 3 * (1 / Real.sqrt 3 + σ) - 1 := by
    linarith only [hl, hσ]
  nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hσ') hf]

/-- The variance estimate for the difference coordinate in eq:stripspair. -/
theorem near_pair_variance {σ τ γ C z : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hσ' : σ ≤ 1 / Real.sqrt 3) (hτ' : τ ≤ 1 / Real.sqrt 3)
    (hdef : (1 - 3 * σ ^ 2) + (1 - 3 * τ ^ 2) ≤ z)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hang : Real.sqrt (1 - γ ^ 2) ≤ C * z) :
    (σ ^ 2 + τ ^ 2 - 2 * γ * σ * τ) / 4 ≤ (1 + C ^ 2) * z ^ 2 := by
  have hdσ := sd_deficit_le hσ hσ'
  have hdτ := sd_deficit_le hτ hτ'
  have hgap : |σ - τ| ≤ z := by
    rw [abs_le]
    constructor <;> linarith only [hdσ, hdτ, hσ', hτ', hdef]
  have hgap2 : (σ - τ) ^ 2 ≤ z ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgap 2
  have hprod : σ * τ ≤ 1 := by
    nlinarith only [hdσ, hdτ, hσ', hτ', sq_nonneg (σ - τ)]
  have hγsq : γ ^ 2 ≤ γ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hγ' hγ
  have hangle : 1 - γ ≤ (C * z) ^ 2 := by
    calc
      1 - γ ≤ 1 - γ ^ 2 := by linarith only [hγsq]
      _ = Real.sqrt (1 - γ ^ 2) ^ 2 :=
        (Real.sq_sqrt (sub_nonneg.mpr (hγsq.trans hγ'))).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hang 2
  have hcross := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hγ')
  nlinarith only [hgap2, hangle, hcross, sq_nonneg z, sq_nonneg (C * z)]

/-- The scalar estimate bounds the mean of the average coordinate. -/
theorem average_mean_le {a b κ d₁ d₂ z : ℝ}
    (hκ : 0 < κ)
    (ha : κ * a ^ 2 ≤ d₁) (hb : κ * b ^ 2 ≤ d₂)
    (hdef : d₁ + d₂ ≤ z) :
    |(a + b) / 2| ≤ Real.sqrt (z / (2 * κ)) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (by positivity : 0 < 2 * κ)]
  nlinarith only [ha, hb, hdef, mul_nonneg hκ.le (sq_nonneg (a - b))]

/-- Both estimates of eq:stripspair under the small-deficit hypothesis
`z ≤ 2 * p`, with the scalar hypotheses in second-moment form. -/
theorem stripspair {σ τ γ C z p κ a b : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hσ' : σ ≤ 1 / Real.sqrt 3) (hτ' : τ ≤ 1 / Real.sqrt 3)
    (hdef : (1 - 3 * σ ^ 2) + (1 - 3 * τ ^ 2) ≤ z)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hang : Real.sqrt (1 - γ ^ 2) ≤ C * z)
    (hκ : 0 < κ)
    (ha : 3 * (σ ^ 2 + a ^ 2) - 1 ≤ (3 - κ) * a ^ 2)
    (hb : 3 * (τ ^ 2 + b ^ 2) - 1 ≤ (3 - κ) * b ^ 2)
    (hzp : z ≤ 2 * p) :
    (σ ^ 2 + τ ^ 2 - 2 * γ * σ * τ) / 4 ≤ 4 * (1 + C ^ 2) * p ^ 2 ∧
    |(a + b) / 2| ≤ Real.sqrt (1 / κ) * Real.sqrt p := by
  have hma : κ * a ^ 2 ≤ 1 - 3 * σ ^ 2 := by
    nlinarith only [ha]
  have hmb : κ * b ^ 2 ≤ 1 - 3 * τ ^ 2 := by
    nlinarith only [hb]
  have hz : 0 ≤ z :=
    (add_nonneg ((mul_nonneg hκ.le (sq_nonneg a)).trans hma)
      ((mul_nonneg hκ.le (sq_nonneg b)).trans hmb)).trans hdef
  constructor
  · calc
      _ ≤ (1 + C ^ 2) * z ^ 2 :=
        near_pair_variance hσ hτ hσ' hτ' hdef hγ hγ' hang
      _ ≤ (1 + C ^ 2) * (2 * p) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzp 2) (by positivity)
      _ = 4 * (1 + C ^ 2) * p ^ 2 := by ring
  · calc
      _ ≤ Real.sqrt (2 * p / (2 * κ)) :=
        average_mean_le hκ hma hmb (hdef.trans hzp)
      _ = Real.sqrt (1 / κ) * Real.sqrt p := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / κ)]
        congr 1
        field_simp

end Diagonal.PairEstimates
