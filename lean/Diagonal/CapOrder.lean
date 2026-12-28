-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderAxes
public import Diagonal.CapOrderCurvature
public import Diagonal.CapOrderVanish

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder

variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

/-- The scalar asymptotic for the actual whitened family, independently
of the comparison with the nearest unrestricted reference. -/
theorem entropy_asymptotic (ha : small a) (h : TwoCapFamily a t A f) (hm : moderate a) :
    ratio (fun n => G (f n)) (fun n => (4/5) * entropyScale (a n)) :=
  moderate_ratio curvature ha h hm

/-- The divergence regime does not require the local TV comparison. -/
theorem vanishing_overlap (ha : small a) (h : TwoCapFamily a t A f)
    (hd : Tendsto (fun n : ℕ => Real.sqrt n * a n * Real.log (Real.exp 1 / a n)) atTop atTop) :
    Tendsto (fun n => ec (f n)) atTop (𝓝 1) :=
  vanishing small_ball axes ha h hd

/-- Sharpness data for any choice of the cap quantiles and positive whitening. -/
theorem sharpness {C : ℝ} (hC : 0 < C) (hr : LocalRows C)
    (a t : ℕ → ℝ) (A : Basis) (f : Family) (ha : small a) (h : TwoCapFamily a t A f) :
    ratio (fun n => d (f n)) a ∧
    (moderate a → ratio (fun n => G (f n)) (fun n => (4/5) * entropyScale (a n))) ∧
    Tendsto (fun n => G (f n)) atTop (𝓝 0) :=
  ⟨dist_ratio hC hr ha h, entropy_asymptotic ha h, gap_zero ha h⟩

/-- Theorem 13.1. -/
theorem rotation {C : ℝ} (hC : 0 < C) (hr : LocalRows C) : RotationClaim := by
  let c := min (1/20000) (25600*C)⁻¹
  refine ⟨c,55,by unfold c; positivity,by norm_num,?_⟩
  intro a ha
  obtain ⟨t,A,f,h⟩ := make_family ha
  obtain ⟨hs,hl⟩ := cap_law h
  obtain ⟨hd,hg,hz⟩ := sharpness hC hr a t A f ha h
  refine ⟨f,hs,hl.mono (fun _ hn => hn.2.1),hd,?_,hz,hg,?_,vanishing_overlap ha h⟩
  · filter_upwards [good ha h,gap_order ha h] with n hn he
    exact ⟨(mul_le_mul_of_nonneg_right (show c ≤ 1/20000 from min_le_left _ _)
      hn.nonneg.le).trans (by linarith [he.1]), he.2⟩
  · filter_upwards [good ha h,matched_lower hC hr ha h] with n hn he
    have hh := mul_le_mul_of_nonneg_right (show c ≤ (25600*C)⁻¹ from min_le_right _ _)
      hn.matched_nonneg
    exact ⟨hh.trans he.1,hh.trans he.2⟩

end Diagonal.Transition.CapOrder
