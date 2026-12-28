-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceProduct
public import Diagonal.StrictTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Tilt
variable {n : ℕ} {u : V n} {g : Fin n → ℝ → ℝ} {f : Density n}

def L (f : Density n) := Real.log (1 / tv f (cube n))

theorem log_pos (ht : 0 < tv f (cube n)) (ht' : tv f (cube n) < 1) :
    0 < L f := Real.log_pos (one_lt_one_div ht ht')

theorem omit_exp {F : V n → ℝ} {d : ℝ} (hf : IsLaw f) (ht : 0 < tv f (cube n))
    (hc : Continuous F) (h : (∫ x, Real.exp (F x) * cube n x) ≤ 4 * Real.exp d) :
    (∫ x, F x ∂omittedLaw f) ≤ d + L f + 4 := by
  let := omitted_prob hf ht
  let b := d + L f
  have he : Real.exp b = Real.exp d / tv f (cube n) := by
    rw [show b = d + Real.log (1 / tv f (cube n)) from rfl,Real.exp_add,Real.exp_log (by positivity)]
    ring
  have hi : (∫ x, Real.exp (F x - b) ∂omittedLaw f) ≤ 4 := by
    rw [omitted_integral hf]
    have htest : Integrable (fun x => Real.exp (F x - b) * omitted f x) := by
      refine ((cube_int hc.rexp).div_const (Real.exp d)).mono'
        (((hc.sub continuous_const).rexp).aestronglyMeasurable.mul
          (omitted_int hf).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (omitted_nonneg _ _)),
        Real.exp_sub,he,omitted]
      have hh := max_le (sub_le_self (cube n x) (hf.nonneg x)) ((cube_isLaw n).nonneg x)
      field_simp
      gcongr
    refine (integral_mono htest ((cube_int hc.rexp).div_const (Real.exp d)) ?_).trans ?_
    · intro x
      dsimp only
      rw [Real.exp_sub,he,omitted]
      have hh := max_le (sub_le_self (cube n x) (hf.nonneg x)) ((cube_isLaw n).nonneg x)
      field_simp
      gcongr
    rw [integral_div]
    exact (div_le_iff₀ (Real.exp_pos d)).mpr h
  have hj := omitted_test hf hc
  have hb := integral_mono (hj.sub' (integrable_const b))
    (omitted_test hf (hc.sub continuous_const).rexp)
    (fun x => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (F x - b)))
  rw [integral_sub hj (integrable_const b),integral_const,probReal_univ,one_smul] at hb
  exact (sub_le_iff_le_add'.mp (hb.trans hi))

theorem tilt_bound (hf : IsLaw f) (ht : 0 < tv f (cube n))
    (hu : Signed u) (hn : 0 < n) (hg : ∀ i, Residual (g i)) (s : ℝ) :
    (∫ x, s * |coord u x| + test g x ^ 2 / 128 ∂omittedLaw f) ≤ budget s n + L f + 4 := by
  have hc := cont_coord u
  have ht' := cont_test hg
  let T := fun a : ℝ => fun x => Real.exp (a * coord u x + test g x ^ 2 / 128)
  have hT (a) : Continuous (T a) := by unfold T; fun_prop
  apply omit_exp hf ht (by fun_prop)
  refine (integral_mono (cube_int (by fun_prop)) ((cube_int (hT s)).add (cube_int (hT (-s)))) ?_).trans ?_
  · intro x
    simp only [Pi.add_apply,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ ((cube_isLaw n).nonneg x)
    rcases le_total 0 (coord u x) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)
  simp only [Pi.add_apply]
  rw [integral_add (cube_int (hT s)) (cube_int (hT (-s)))]
  have h := tilted_square hu hn hg s
  have h' := tilted_square hu hn hg (-s)
  rw [show budget (-s) n = budget s n by unfold budget; ring] at h'
  unfold T
  linarith only [h,h']

end Diagonal.Transition.Tilt
