-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ZeroRowCost
public import Diagonal.PredictionError
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Transition.ZeroRow
open Envelope Crossing
variable {n : ℕ}

variable {f : Density n} {D M : Sq n} {v e : ℝ}

theorem normalized (hf : IsLaw f) (T : Frame n) :
    normalizedCov f T = (3:ℝ) • cov (LogConcaveEntropy278.Affine.transform T.symm 0 f) := by
  have h : cov (LogConcaveEntropy278.Affine.transform T.symm 0 f) =
      LogConcaveEntropy278.Affine.mat T.symm * cov f *
        (LogConcaveEntropy278.Affine.mat T.symm)ᵀ :=
      (hf.asLogLaw.affine T.symm 0).2.1
  rw [normalizedCov,h,Matrix.mul_smul,Matrix.smul_mul]

theorem covariance_pos (hf : IsLaw f) (T : Frame n) : (normalizedCov f T).PosDef := by
  rw [normalized hf]
  exact (Match.map_law T.symm hf).cov_posDef.smul (by norm_num : (0:ℝ)<3)

/-- Only the error matrix pays the factor √n in the trace estimate. -/
theorem norm_trace (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (hv : 0 < v) (he : e ≤ 1) (ha : ‖M - 1 + (2*v) • D‖ ≤ v*e) :
    ‖M - 1‖ ≤ 3*v ∧ |(M - 1).trace| ≤ Real.sqrt n*v*e + 2*v := by
  let E := M - 1 + (2*v) • D
  have hnorm : ‖(2*v) • D‖ ≤ 2*v := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*v)]
    exact mul_le_of_le_one_right (by positivity) ((frob_le_trace hd).trans ht)
  have htrace : |((2*v) • D).trace| ≤ 2*v := by
    rw [trace_smul,smul_eq_mul,abs_of_nonneg
      (mul_nonneg (by positivity) hd.trace_nonneg)]
    exact mul_le_of_le_one_right (by positivity) ht
  rw [show M - 1 = E - (2*v) • D from (add_sub_cancel_right _ _).symm,trace_sub]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    have hl : ‖E‖ ≤ v := ha.trans (mul_le_of_le_one_right hv.le he)
    linarith only [hnorm,hl]
  refine (abs_sub _ _).trans (add_le_add ((trace_bound E).trans ?_) htrace)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)

theorem sqrt_error {x : ℝ} (hx : 0 < x) (hl : |Real.log x| ≤ 1) :
    |Real.sqrt x - 1| ≤ |Real.log x| := by
  have he : Real.sqrt x = Real.exp (Real.log x / 2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt hx.le,sq,← Real.exp_add,add_halves,Real.exp_log hx]
  rw [he]
  have h1 : |Real.log x / 2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  refine (Real.abs_exp_sub_one_le h1).trans_eq ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem det_error (hm : M.PosDef) (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (hn : 1 ≤ Real.sqrt n) (hv : 0 < v) (he : e ≤ 1) (hb : Real.sqrt n*v ≤ 1/100)
    (ha : ‖M - 1 + (2*v) • D‖ ≤ v*e) :
    |Real.sqrt M.det - 1| ≤ Real.sqrt n*v*e + 20*v := by
  obtain ⟨h1,h2⟩ := norm_trace hd ht hv he ha
  have h3 := le_mul_of_one_le_left hv.le hn
  have hv' : v ≤ 1/100 := h3.trans hb
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hs : ‖M-1‖^2 ≤ 1/4 := by nlinarith
  have h5 := log_error hm.posSemidef hs
  have hl : |Real.log M.det| ≤ Real.sqrt n*v*e + 20*v := by
    have hh := abs_sub_abs_le_abs_sub (Real.log M.det) (M-1).trace
    linarith only [hh,h2,h5,h4,show v^2 ≤ v by nlinarith]
  have hu : |Real.log M.det| ≤ 1 := by
    linarith only [hl,hb,hv',mul_le_of_le_one_right (show 0 ≤ Real.sqrt n * v by positivity) he]
  exact (sqrt_error hm.det_pos hu).trans hl

theorem frame_cost (hf : IsLaw f) (T : Frame n) (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (hn : 1 ≤ Real.sqrt n) (hv : 0 < v) (he : e ≤ 1) (hb : Real.sqrt n*v ≤ 1/100)
    (htv : tv f (reference T) ≤ v)
    (ha : ‖normalizedCov f T - 1 + (2*v) • D‖ ≤ v*e) :
    Envelope.cost f T ≤ Real.sqrt n*v*e + 22*v := by
  have h := det_error (covariance_pos hf T) hd ht hn hv he hb ha
  unfold Envelope.cost
  linarith only [h,htv]

theorem dc_le_avoid (hf : IsLaw f) (T U : Frame n) (hu : Matched f U) :
    dc f ≤ 1 - avg (zero (perturb T U) Finset.univ) + Envelope.cost f T := by
  have hc : dc f ≤ tv f (reference U) :=
    ciInf_le (f := fun A : {A : Frame n // Matched f A} => tv f (reference A.val))
      ⟨0,by rintro _ ⟨A,rfl⟩; exact tv_nonneg _ _⟩ ⟨U,hu⟩
  have h := (abs_le.mp (tv_hit hf T ⟨U,hu⟩)).1
  change -Envelope.cost f T ≤ 1 - tv f (reference U) - hit T U at h
  rw [hit_eq] at h
  linarith only [hc,h]

def remainder (u e r w : ℝ) : ℝ :=
  e + r + 23*w + crossingConst * (r+w+4*u)

/-- Finite-dimensional relative estimate in near-cube coordinates. -/
theorem finite_bound (hf : IsLaw f) (T U : Frame n) (hu : Matched f U)
    (hd : D.PosSemidef) (ht : D.trace ≤ 1) (hn : 1 ≤ Real.sqrt n)
    (hv : 0 < v) (he : e ≤ 1) (hb : Real.sqrt n*v ≤ 1/100)
    (htv : tv f (reference T) ≤ v)
    (ha : ‖normalizedCov f T - 1 + (2*v) • D‖ ≤ v*e)
    {r ε : ℝ} (hr : ‖perturb T U - (-v) • D‖ ≤ v*r) (hr' : r ≤ 1)
    (hsmall : total (perturb T U) Finset.univ ≤ 1)
    (hclt : meanRows D ≤ Correction.rows D * (2 * Transition.bound 0) + Real.sqrt n * ε) :
    let u := Real.sqrt n*v
    dc f ≤ u * (Correction.rows D / Real.sqrt n * Transition.bound 0 +
      ε/2 + remainder u e r (Real.sqrt n)⁻¹) := by
  dsimp only
  have hpos : Real.sqrt n ≠ 0 := by linarith
  have hvv : Real.sqrt n*v*(Real.sqrt n)⁻¹ = v := by field_simp
  have hrw : Real.sqrt n*v*(Correction.rows D / Real.sqrt n) = v * Correction.rows D := by
    field_simp
  have hc := crossing_bound (perturb T U) D hv hd ht hr hr' hsmall
  dsimp only at hc
  have hfr := frame_cost hf T hd ht hn hv he hb htv ha
  unfold remainder
  rw [mul_add (Real.sqrt n*v),mul_add (Real.sqrt n*v) (_ * Transition.bound 0),
    ← mul_assoc _ _ (Transition.bound 0),hrw]
  linarith only [hv,dc_le_avoid hf T U hu,hfr,hc,mul_le_mul_of_nonneg_left hclt hv.le,
    hvv,congrArg (fun x => crossingConst*x) hvv]

end Diagonal.Transition.ZeroRow

