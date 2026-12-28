-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

private lemma hellinger_sq_sub_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma hellinger_weighted_sq (a b t : ℝ) :
    2 * t * |a ^ 2 - b ^ 2| ≤
      (a - b) ^ 2 + 2 * t ^ 2 * (a ^ 2 + b ^ 2) := by
  have h := mul_nonneg (sq_nonneg t) (sq_nonneg (a - b))
  rcases le_total (a ^ 2) (b ^ 2) with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith only [h, sq_nonneg (a - b + t * (a + b))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    nlinarith only [h, sq_nonneg (a - b - t * (a + b))]

private lemma hellinger_integrable {n : ℕ} {f g : Density n}
    (hf : IsLaw f) (hg : IsLaw g) :
    Integrable (fun x => (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) := by
  have hfm : AEStronglyMeasurable (fun x => Real.sqrt (f x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      hf.integrable.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun x => Real.sqrt (g x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      hg.integrable.aestronglyMeasurable
  apply (hf.integrable.add hg.integrable).mono' ((hfm.sub hgm).pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hellinger_sq_sub_le_add (hf.nonneg x) (hg.nonneg x)

set_option backward.isDefEq.respectTransparency false in
theorem tv_sq_le_J {n : ℕ} {f : Density n} (hf : IsLaw f) (hg : IsLaw (cube n)) :
    tv f (cube n) ^ 2 ≤ J f := by
  have hi := hellinger_integrable hf hg
  have habs : Integrable (fun x => |f x - cube n x|) :=
    (hf.integrable.sub hg.integrable).abs
  have hsum : Integrable (fun x => f x + cube n x) :=
    hf.integrable.add hg.integrable
  let t : ℝ := tv f (cube n) / 2
  have hineq :
      2 * t * (∫ x, |f x - cube n x|) ≤ J f + 2 * t ^ 2 * 2 := by
    calc
      2 * t * (∫ x, |f x - cube n x|) =
          ∫ x, 2 * t * |f x - cube n x| := by
        rw [integral_const_mul]
      _ ≤ ∫ x, ((Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2 +
          2 * t ^ 2 * (f x + cube n x)) := by
        apply integral_mono (habs.const_mul (2 * t))
          (hi.add (hsum.const_mul (2 * t ^ 2)))
        intro x
        change 2 * t * |f x - cube n x| ≤
          (Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2 +
            2 * t ^ 2 * (f x + cube n x)
        have hx := hellinger_weighted_sq
          (Real.sqrt (f x)) (Real.sqrt (cube n x)) t
        rw [Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x)] at hx
        exact hx
      _ = J f + 2 * t ^ 2 * 2 := by
        rw [integral_add hi (hsum.const_mul (2 * t ^ 2)),
          integral_const_mul, integral_add hf.integrable hg.integrable,
          hf.mass, hg.mass]
        norm_num [J]
  dsimp only [t, tv] at hineq ⊢
  nlinarith only [hineq]

theorem J_le_two {n : ℕ} {f : Density n} (hf : IsLaw f) (hg : IsLaw (cube n)) :
    J f ≤ 2 := by
  change (∫ x, (Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2) ≤ 2
  calc
    (∫ x, (Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2) ≤
        ∫ x, (f x + cube n x) := by
      apply integral_mono (hellinger_integrable hf hg)
        (hf.integrable.add hg.integrable)
      intro x
      exact hellinger_sq_sub_le_add (hf.nonneg x) (hg.nonneg x)
    _ = 2 := by
      rw [integral_add hf.integrable hg.integrable, hf.mass, hg.mass]
      norm_num

end Diagonal
