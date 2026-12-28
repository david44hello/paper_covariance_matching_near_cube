-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.Spill

private lemma const_integrable (b c : ℝ) :
    Integrable (fun _ : ℝ => c) (volume.restrict (Icc (-b) b)) := by
  change IntegrableOn (fun _ : ℝ => c) (Icc (-b) b)
  exact integrableOn_const isCompact_Icc.measure_lt_top.ne

private lemma integral_const_strip {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    (∫ _u in Icc (-b) b, c) = 2 * b * c := by
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- The pointwise estimate used in eq:stripspill. -/
lemma spill_pointwise {e d F r D : ℝ}
    (hd : d ^ 2 ≤ 8 * D) (heq : e - d = F - 2 * r) :
    (e + d) ^ 2 ≤ 9 * (F - 2 * r) ^ 2 + 36 * D := by
  rw [← heq]
  nlinarith only [hd, sq_nonneg (4 * (e - d) - d)]

/-- The integrated spill estimate before applying the loss bounds.
The cap mass D is nonnegative, also when the interval is degenerate.
Measurability of the squared discrepancy is explicit because Lean's
integral of a nonintegrable function is zero. -/
theorem stripspill_integral {b r D : ℝ} {e d F : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hi : IntegrableOn (fun u => (e u + d u) ^ 2) (Icc (-b) b))
    (he : ∀ᵐ u ∂volume.restrict (Icc (-b) b), 0 ≤ e u)
    (hd : ∀ᵐ u ∂volume.restrict (Icc (-b) b), 0 ≤ d u)
    (hdepth : ∀ᵐ u ∂volume.restrict (Icc (-b) b), d u ^ 2 ≤ 8 * D)
    (heq : ∀ᵐ u ∂volume.restrict (Icc (-b) b), e u - d u = F u - 2 * r)
    (hm : AEStronglyMeasurable (fun u => (F u - 2 * r) ^ 2)
      (volume.restrict (Icc (-b) b))) :
    (∫ u in Icc (-b) b, (e u + d u) ^ 2) ≤
      9 * (∫ u in Icc (-b) b, (F u - 2 * r) ^ 2) + 72 * b * D := by
  · have hF : Integrable (fun u => (F u - 2 * r) ^ 2)
        (volume.restrict (Icc (-b) b)) := by
      refine hi.mono' hm ?_
      filter_upwards [he, hd, heq] with u heu hdu hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hu]
      nlinarith only [mul_nonneg heu hdu]
    have h9 : Integrable (fun u => 9 * (F u - 2 * r) ^ 2)
        (volume.restrict (Icc (-b) b)) := hF.const_mul 9
    have hc := const_integrable b (36 * D)
    have hmajor : Integrable (fun u => 9 * (F u - 2 * r) ^ 2 + 36 * D)
        (volume.restrict (Icc (-b) b)) := h9.add hc
    calc
      (∫ u in Icc (-b) b, (e u + d u) ^ 2) ≤
          ∫ u in Icc (-b) b, (9 * (F u - 2 * r) ^ 2 + 36 * D) := by
        apply integral_mono_ae hi hmajor
        filter_upwards [hdepth, heq] with u hdu hu
        exact spill_pointwise hdu hu
      _ = 9 * (∫ u in Icc (-b) b, (F u - 2 * r) ^ 2) + 72 * b * D := by
        rw [integral_add h9 hc, integral_const_mul, integral_const_strip hb]
        ring

/-- Equation eq:stripspill with the absolute constant 81.
Only the upper bound on p is needed here. -/
theorem stripspill {b r D k p A : ℝ} {e d F : ℝ → ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hp' : p ≤ 1)
    (hD : 0 ≤ D) (hDA : D ≤ k * A)
    (hi : IntegrableOn (fun u => (e u + d u) ^ 2) (Icc (-b) b))
    (he : ∀ᵐ u ∂volume.restrict (Icc (-b) b), 0 ≤ e u)
    (hd : ∀ᵐ u ∂volume.restrict (Icc (-b) b), 0 ≤ d u)
    (hdepth : ∀ᵐ u ∂volume.restrict (Icc (-b) b), d u ^ 2 ≤ 8 * D)
    (heq : ∀ᵐ u ∂volume.restrict (Icc (-b) b), e u - d u = F u - 2 * r)
    (hm : AEStronglyMeasurable (fun u => (F u - 2 * r) ^ 2)
      (volume.restrict (Icc (-b) b)))
    (hF : (∫ u in Icc (-b) b, (F u - 2 * r) ^ 2) ≤ k * p * A) :
    (∫ u in Icc (-b) b, (e u + d u) ^ 2) ≤ 81 * k * A := by
  refine (stripspill_integral hb hi he hd hdepth heq hm).trans ?_
  have hkA : 0 ≤ k * A := hD.trans hDA
  have hpA := mul_le_mul_of_nonneg_right hp' hkA
  have hbD := mul_le_mul_of_nonneg_right hb' hD
  nlinarith only [hF, hDA, hpA, hbD]

/-- Integrating the pointwise depth bound over the central interval. -/
theorem integral_depth_le {b D : ℝ} {d : ℝ → ℝ}
    (hdint : IntegrableOn d (Icc (-b) b))
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hdepth : ∀ᵐ u ∂volume.restrict (Icc (-b) b), d u ^ 2 ≤ 8 * D) :
    (∫ u in Icc (-b) b, d u) ≤ 2 * Real.sqrt (8 * D) := by
  · calc
      (∫ u in Icc (-b) b, d u) ≤
          ∫ _u in Icc (-b) b, Real.sqrt (8 * D) := by
        apply integral_mono_ae hdint (const_integrable b (Real.sqrt (8 * D)))
        filter_upwards [hdepth] with u hu
        exact Real.le_sqrt_of_sq_le hu
      _ = 2 * b * Real.sqrt (8 * D) := integral_const_strip hb _
      _ ≤ 2 * Real.sqrt (8 * D) := by
        nlinarith only [mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg (8 * D))]

/-- The distance estimate following eq:stripdepth, with constant 25/2. -/
theorem delta_sq_le {b D p δ : ℝ} {d : ℝ → ℝ}
    (hdint : IntegrableOn d (Icc (-b) b))
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hdepth : ∀ᵐ u ∂volume.restrict (Icc (-b) b), d u ^ 2 ≤ 8 * D)
    (htv : 2 * p * δ ≤ D + ∫ u in Icc (-b) b, d u) :
    p ^ 2 * δ ^ 2 ≤ (25 / 2 : ℝ) * D := by
  have hi := integral_depth_le hdint hb hb' hdepth
  have hcap : 2 * D ≤ Real.sqrt (8 * D) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_le_mul_of_nonneg_right hD' hD]
  have hlin : 4 * (p * δ) ≤ 5 * Real.sqrt (8 * D) := by
    nlinarith only [htv, hi, hcap]
  have hsq := mul_le_mul hlin hlin
    (show 0 ≤ 4 * (p * δ) by positivity)
    (show 0 ≤ 5 * Real.sqrt (8 * D) by positivity)
  have hsqrt := Real.sq_sqrt (show 0 ≤ 8 * D by positivity)
  nlinarith only [hsq, hsqrt]

/-- Substituting the cap loss estimate gives the bound in terms of A. -/
theorem delta_sq_le_loss {b D p δ k A : ℝ} {d : ℝ → ℝ}
    (hdint : IntegrableOn d (Icc (-b) b))
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hD' : D ≤ 2) (hDA : D ≤ k * A)
    (hdepth : ∀ᵐ u ∂volume.restrict (Icc (-b) b), d u ^ 2 ≤ 8 * D)
    (htv : 2 * p * δ ≤ D + ∫ u in Icc (-b) b, d u) :
    p ^ 2 * δ ^ 2 ≤ (25 / 2 : ℝ) * k * A := by
  refine (delta_sq_le hdint hb hb' hp hδ hD hD' hdepth htv).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hDA (by norm_num)

end Diagonal.Spill
