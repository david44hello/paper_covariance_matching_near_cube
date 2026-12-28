-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PredictionLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Prediction
open Transition
variable {n : ℕ} {q : ℝ} {f : Density n}

theorem null_score (hn : ∀ x, 0 ≤ f x) (hi : Integrable f) (hq : (∫ x, f x) = 0) :
    massScore f = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp hq
  ext i j
  rw [massScore,Matrix.of_apply,Matrix.zero_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  simp [hx]

theorem cut_estimate (h : Deletion f q) (hq : q < 1) :
    ‖Real.sqrt n • massScore f‖ ≤
      scale n q * (2 + Real.sqrt 120 / Real.sqrt (Real.log (1/q))) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg n)]
  refine (mul_le_mul_of_nonneg_left h.norm (Real.sqrt_nonneg _)).trans_eq ?_
  have hl := Real.log_pos (one_lt_one_div h.pos hq)
  have hs := Real.sq_sqrt hl.le
  have hp := Real.sqrt_pos.mpr hl
  rw [scale,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 120)]
  rw [← mul_assoc, mul_assoc _ (Real.log _),mul_add (Real.log _)]
  congr 1
  rw [show Real.log (1/q) * (Real.sqrt 120 / Real.sqrt (Real.log (1/q))) =
      Real.sqrt 120 * Real.sqrt (Real.log (1/q)) by
    generalize Real.log (1/q) = t at hs hp ⊢
    rw [← mul_div_assoc, div_eq_iff hp.ne', mul_assoc,← sq,hs,mul_comm]]
  ring

theorem deleted_norm {q : ℕ → ℝ} {b : ℝ} (hq : small q)
    (hs : Tendsto (fun n => scale n (q n)) atTop (𝓝 b))
    {f : Family} (hf : ∀ᶠ n in atTop, Deletion (f n) (q n)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ‖Real.sqrt n • massScore (f n)‖ ≤ 2*b + δ := by
  intro δ hδ
  have hu : Tendsto (fun n => Real.sqrt 120 / Real.sqrt (Real.log (1/q n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (CapScale.log_inv_atTop hq))
  have hv := hs.mul (hu.const_add 2)
  rw [add_zero,mul_comm b] at hv
  filter_upwards [hf,hq.1,hv.eventually_lt_const (lt_add_of_pos_right _ hδ)] with n hn hp h
  exact (cut_estimate hn hp.2).trans h.le

end Diagonal.Prediction

namespace Diagonal.Envelope.Cuts
open Prediction
variable {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k} (X : Cuts b M B)

def omittedPart (n : ℕ) (j : Fin M.k) : Density n := (X.cap n j).indicator (cube n)

theorem cap_meas (n : ℕ) (j : Fin M.k) : MeasurableSet (X.cap n j) :=
  measurableSet_lt measurable_const (dot_cont _).abs.measurable

theorem part_int (n : ℕ) (j : Fin M.k) : Integrable (X.omittedPart n j) :=
  (cube_isLaw n).integrable.indicator (X.cap_meas _ _)

theorem part_nn (n : ℕ) (j : Fin M.k) (x : V n) : 0 ≤ X.omittedPart n j x :=
  indicator_nonneg (fun _ _ => (cube_isLaw _).nonneg _) _

theorem part_mass (j : Fin M.k) : ∀ᶠ n in atTop,
    (∫ x, X.omittedPart n j x) = rate (b * X.l j) n := by
  filter_upwards [X.levels] with n hn
  rw [omittedPart,integral_indicator (X.cap_meas n j)]
  change tail (axes (B n) X.O j) (X.s n j) = _
  rw [(hn j).2,rate,rate]
  ring

theorem part_score (n : ℕ) (j : Fin M.k) :
    X.omitted n j = Real.sqrt n • massScore (X.omittedPart n j) := by
  ext i l
  rw [omitted,Matrix.of_apply,← integral_indicator (X.cap_meas n j),Matrix.smul_apply,
    smul_eq_mul,massScore,Matrix.of_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ X.cap n j <;> simp [omittedPart,hx,Transition.testEntry]
  ring

theorem spectral_bound (hb : 0 < b) : X.Spectral := by
  intro j δ hδ
  simp_rw [X.part_score]
  rcases (X.nonneg j).eq_or_lt with h|h
  · filter_upwards [X.part_mass j] with n hn
    rw [← h,mul_zero,rate,mul_zero,zero_div] at hn
    rw [null_score (X.part_nn n j) (X.part_int n j) hn,smul_zero,norm_zero,← h,mul_zero,zero_add]
    exact hδ.le
  have hbj := mul_pos hb h
  have hq : Transition.small (rate (b*X.l j)) :=
    CapScale.small_of_pos (rate_pos hbj) (rate_zero _)
  have hs := (rate_transfer (a := rate (b*X.l j)) hbj
    (tendsto_const_nhds.congr' ((rate_pos hbj).mono fun n hn => (div_self hn.ne').symm))).2.2
  rw [mul_assoc]
  apply deleted_norm hq hs (f := fun n => X.omittedPart n j) _ δ hδ
  filter_upwards [X.part_mass j,rate_pos hbj] with n hn hp
  refine ⟨hp,X.part_nn _ _,?_,X.part_int _ _,hn⟩
  intro x
  by_cases hx : x ∈ X.cap n j
  · simp [omittedPart,hx]
  simpa only [omittedPart,indicator_of_notMem hx] using (cube_isLaw n).nonneg x

end Diagonal.Envelope.Cuts
