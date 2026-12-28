-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityMatrix
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity
open scoped ContDiff

/-- The same choice is used for the marginal, rectangle and directional estimates. -/
structure Test (h : ℝ → ℝ) (H : ℝ) : Prop extends BoundedTest h H where
  smooth : ContDiff ℝ ∞ h
  odd : ∀ x, h (-x) = -h x
  support : ∀ x, 3 / 8 ≤ |x| → h x = 0
  normalized : Eval (fun t => h t * t * line t) (1/3)

theorem line_int {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun t => g t * line t) := by
  have he : (fun t => g t * line t) = (Icc (-1:ℝ) 1).indicator (fun t => g t * (1/2)) := by
    ext x
    simp [line, abs_le, indicator]
  rw [he, integrable_indicator_iff measurableSet_Icc]
  exact (hg.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc

theorem line_odd {g : ℝ → ℝ} (hg : Continuous g) (ho : ∀ x, g (-x) = -g x) :
    Eval (fun t => g t * line t) 0 := by
  refine ⟨line_int hg, ?_⟩
  have he := integral_neg_eq_self (fun t => g t * line t) volume
  simp only [ho, show ∀ t, line (-t) = line t by simp [line], neg_mul, integral_neg] at he
  linarith

variable {h : ℝ → ℝ} {H : ℝ}

theorem Test.zero (t : Test h H) : Eval (fun x => h x * line x) 0 :=
  line_odd t.cont t.odd

theorem Test.even_sq (t : Test h H) : Eval (fun x => h x ^ 2 * x * line x) 0 := by
  refine line_odd (g := fun x => h x ^ 2 * x) ((t.cont.pow 2).mul continuous_id) ?_
  intro x
  simp [t.odd]

theorem Test.square (t : Test h H) : BoundedTest (fun x => h x ^ 2) (H^2) := by
  refine ⟨t.cont.pow 2, pow_pos t.pos _, fun x hx => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (t.bdd _ hx) 2

theorem Test.compact (t : Test h H) : HasCompactSupport h := by
  refine HasCompactSupport.intro (K := Icc (-(3/8):ℝ) (3/8)) isCompact_Icc ?_
  intro x hx
  exact t.support x (le_of_not_ge (fun h' => hx (abs_le.mp h')))



theorem exists_test : ∃ (h : ℝ → ℝ) (H : ℝ), Test h H := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/4, 3/8, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun x => x * (b x + b (-x))
  have hg : ContDiff ℝ ∞ g :=
    contDiff_id.mul (b.contDiff.add (b.contDiff.comp contDiff_id.neg))
  let w := fun x => g x * x * line x
  have hw : Integrable w := line_int (hg.continuous.mul continuous_id)
  have wn (x : ℝ) : 0 ≤ w x := by
    have hline : 0 ≤ line x := by unfold line; split <;> norm_num
    unfold w g
    rw [mul_right_comm x _ x]
    exact mul_nonneg (mul_nonneg (mul_self_nonneg _) (add_nonneg (b.nonneg) (b.nonneg))) hline
  let I := Icc (1/8:ℝ) (1/4)
  have hm : 0 < ∫ x, w x := by
    have hi : IntegrableOn (fun _ : ℝ => (1/128 : ℝ)) I :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    have hl : (∫ _ in I, (1/128:ℝ)) ≤ ∫ x in I, w x := by
      refine setIntegral_mono_on hi hw.integrableOn measurableSet_Icc ?_
      intro x hx
      have hx1 : |x| ≤ 1/4 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have he : b x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx1)
      have he' : b (-x) = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Real.norm_eq_abs]; exact hx1)
      simp only [w,g,line,he,he', ite_eq_left (show |x| ≤ 1 by linarith)]
      nlinarith [hx.1]
    have hp : 0 < ∫ _ in I, (1/128:ℝ) := by
      rw [setIntegral_const, smul_eq_mul]
      norm_num [I, Real.volume_real_Icc]
    exact hp.trans_le (hl.trans (setIntegral_le_integral hw (Eventually.of_forall wn)))
  let c := (1/3) / ∫ x, w x
  have hc : 0 < c := by unfold c; positivity
  have hs : ContDiff ℝ ∞ (fun x => c * g x) := contDiff_const.mul hg
  refine ⟨fun x => c * g x, c * 2, ⟨⟨hs.continuous, by positivity, ?_⟩, hs, ?_, ?_, ?_⟩⟩
  · intro x hx
    have h0 := add_nonneg (b.nonneg (x := x)) (b.nonneg (x := -x))
    rw [abs_mul, abs_of_pos hc, show g x = x * (b x + b (-x)) from rfl, abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    nlinarith [b.le_one (x := x), b.le_one (x := -x)]
  · intro x
    simp only [g, neg_neg]
    ring
  · intro x hx
    have he : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact hx)
    have he' : b (-x) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right,norm_neg,Real.norm_eq_abs]; exact hx)
    simp [g, he, he']
  · have he : (fun t => c * g t * t * line t) = fun t => c * w t := by
      ext t
      simp only [w, mul_assoc]
    rw [he]
    exact ⟨hw.const_mul _, by rw [integral_const_mul]; exact div_mul_cancel₀ _ hm.ne'⟩

end Diagonal.CompactTests

