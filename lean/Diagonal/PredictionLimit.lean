-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PredictionError
public import Diagonal.Envelope

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Prediction
open Transition
open LogConcaveEntropy278.Affine (mat transform)
open Match.Shells
variable {n : ℕ} {f : Density n} {q b : ℝ}

theorem change_scale {D W : Sq n} (hn : 0 < n) (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (h : ‖W - 1 + (2 * entropyScale q) • D‖ ≤ entropyScale q * error q) :
    Real.sqrt n * ‖W - 1 + (2 * b / Real.sqrt n) • D‖ ≤
      scale n q * error q + 2*|b - scale n q| := by
  have hs : 0 < Real.sqrt n := by positivity
  have he : scale n q = Real.sqrt n * entropyScale q := by unfold scale entropyScale; ring
  let c := 2 * (b - scale n q) / Real.sqrt n
  have hc : 2*b/Real.sqrt n = 2*entropyScale q + c := by
    unfold c
    rw [he]
    field_simp
    ring
  have hd' : ‖c • D‖ ≤ |c| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Envelope.frob_le_trace hd).trans ht)
  rw [hc,add_smul,← add_assoc]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h hd')) hs.le).trans_eq ?_
  unfold c
  rw [mul_add,← mul_assoc,← he,abs_div,abs_of_pos hs,mul_div_cancel₀ _ hs.ne',abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem normalized (hf : IsLaw f) (T : Frame n) :
    Envelope.normalizedCov f T = (3:ℝ) • cov (transform T.symm 0 f) := by
  have h : cov (transform T.symm 0 f) = mat T.symm * cov f * (mat T.symm)ᵀ :=
    (hf.asLogLaw.affine T.symm 0).2.1
  rw [Envelope.normalizedCov,h,Matrix.mul_smul,Matrix.smul_mul]

theorem limiting_error {q : ℕ → ℝ} (hq : small q)
    (hb : Tendsto (fun n => scale n (q n)) atTop (𝓝 b)) :
    Tendsto (fun n => scale n (q n)*error (q n) + 2*|b-scale n (q n)|) atTop (𝓝 0) := by
  simpa using (hb.mul (error_limit hq)).add ((hb.const_sub b).abs.const_mul 2)

/-- Section 16 covariance expansion, with relative control of the error
and a trace bound of exactly one before the limit. -/
theorem profile_cutoff (b : ℝ) : Envelope.ProfileCutoff b := by
  intro f hf T hT
  let g := fun n => transform (T n).symm 0 (f n)
  have hg : ratio (eta g) (fun n => d (f n)) := by
    unfold ratio eta g
    simp only [Match.tv_pull]
    exact hT
  have hq := CapScale.small_of_ratio (small_d hf) hg
  have hb := CapScale.scale_of_ratio (small_d hf) hf.2.2 hg
  intro ε hε
  filter_upwards [hf.1,hq.1,hq.2.eventually_lt_const params.posD,
    (limiting_error hq hb).eventually_lt_const hε,eventually_gt_atTop 0] with n hn ha hd he hn'
  have hl := Match.map_law (T n).symm hn.1
  have hc := Match.map_centered (T n).symm hn.1 hn.2.1
  obtain ⟨D,hD,ht,_,herr⟩ := approximate hl hc ha.1 ha.2 hd
  refine ⟨D,hD,ht.trans (le_add_of_nonneg_right hε.le),?_⟩
  rw [normalized hn.1]
  exact (change_scale (b := b) hn' hD ht herr).trans he.le

end Diagonal.Prediction
