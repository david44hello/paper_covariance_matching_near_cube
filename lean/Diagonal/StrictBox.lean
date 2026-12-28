-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiagonalTail
public import Diagonal.OneDimTilt

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition

private theorem increasing {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, 0 < x → 0 < g x) {x : ℝ} (hx : 0 < x) :
    f 0 < f x := by
  have h : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
    intro y hy
    rw [(hd y).deriv]
    rw [interior_Ici] at hy
    exact hg y hy
  exact h (show (0:ℝ) ∈ Ici 0 from le_rfl) hx.le hx

private theorem positive_aux (x : ℝ) (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t => t*Real.cosh t - Real.sinh t)
      (y*Real.sinh y) y := by
    intro y
    convert ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
      (Real.hasDerivAt_sinh y) using 1
    ring
  simpa using increasing hd (fun y hy => mul_pos hy (Real.sinh_pos_iff.mpr hy)) hx

private theorem positive_score (x : ℝ) (hx : 0 < x) :
    0 < (1+x^2/3)*Real.sinh x - x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t => (1+t^2/3)*Real.sinh t - t * Real.cosh t)
      (y/3 * (y * Real.cosh y - Real.sinh y)) y := by
    intro y
    have h := hasDerivAt_id' y
    convert ((((h.pow 2).div_const 3).const_add 1).mul (Real.hasDerivAt_sinh y)).sub
      (h.mul (Real.hasDerivAt_cosh y)) using 1
    simp only [Pi.pow_apply]
    ring
  simpa using increasing hd (fun y hy => mul_pos (by positivity) (positive_aux y hy)) hx

def discount (y : ℝ) := Real.sinh y / y * Real.exp (-(y^2/6))

theorem discount_strict : StrictAntiOn discount (Ioi 0) := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt discount
      (-((1+y^2/3)*Real.sinh y - y * Real.cosh y) / y^2 * Real.exp (-(y^2/6))) y := by
    have h := hasDerivAt_id' y
    unfold discount
    convert ((Real.hasDerivAt_sinh y).div h hy.ne').mul
      (((h.pow 2).div_const 6).neg.exp) using 1
    simp only [Pi.pow_apply, Pi.div_apply, Pi.neg_apply]
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  intro y hy
  have hy' : 0 < y := interior_subset hy
  rw [(hd y hy').deriv]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (positive_score y hy'))
    (sq_pos_of_pos hy')) (Real.exp_pos _)

theorem discount_mem {x : ℝ} (hx : 0 < x) : discount x ∈ Ioo (0:ℝ) 1 := by
  refine ⟨mul_pos (div_pos (Real.sinh_pos_iff.mpr hx) hx) (Real.exp_pos _),?_⟩
  have hy := half_pos hx
  refine (discount_strict hy hx (half_lt_self hx)).trans_le ?_
  have h := Paths.sharp_sinh _ hy
  rw [discount,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    one_mul,div_le_iff₀ hy,mul_comm]
  exact h

theorem box_exact {t : ℝ} (ht : t ≠ 0) :
    (∫ x, Real.exp (t*x) * Linear.box x) = Real.sinh |t| / |t| := by
  have h : (fun x => Real.exp (t*x) * Linear.box x) =
      OneDim.I.indicator (fun x => Real.exp (t*x) * (1/2)) := by
    ext x
    simp [OneDim.I, Linear.box,indicator,mul_ite]
  rw [h,integral_indicator measurableSet_Icc,integral_mul_const]
  have he := (OneDim.endpoint t).1
  change OneDim.M t * (1/2) = _
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [abs_of_neg ht, Real.sinh_neg, neg_div_neg_eq]
    rw [eq_div_iff ht.ne]
    linarith
  · rw [abs_of_pos ht, eq_div_iff ht.ne']
    linarith

theorem box_trivial (t : ℝ) :
    (∫ x, Real.exp (t*x) * Linear.box x) ≤ Real.exp |t| := by
  have h : (fun x => Real.exp (t*x) * Linear.box x) =
      OneDim.I.indicator (fun x => Real.exp (t*x) * (1/2)) := by
    ext x
    simp [OneDim.I,Linear.box,indicator,mul_ite]
  rw [h,integral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ _ : ℝ in OneDim.I, Real.exp |t| * (1/2) := by
      refine setIntegral_mono_on (ContinuousOn.integrableOn_Icc (by fun_prop))
        continuousOn_const.integrableOn_Icc measurableSet_Icc ?_
      intro x hx
      have h' := mul_le_of_le_one_right (abs_nonneg t) (abs_le.mpr hx)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        ((le_abs_self _).trans (by rwa [abs_mul]))) (by norm_num)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,OneDim.I,Real.volume_real_Icc_of_le (by norm_num)]
      ring

/-- A fixed improvement on the subgaussian exponent away from zero. -/
theorem strict_box {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ ∀ t : ℝ, ε ≤ |t| →
      (∫ x, Real.exp (t*x)*Linear.box x) ≤ Real.exp ((1-c)*t^2/6) := by
  have h := discount_mem hε
  let c := min (1/2) (-Real.log (discount ε)/24)
  have hc : 0 < c := lt_min (by norm_num)
    (div_pos (neg_pos.mpr (Real.log_neg h.1 h.2)) (by norm_num))
  have hc' : c ≤ 1/2 := min_le_left _ _
  refine ⟨c,hc,hc',fun t ht => ?_⟩
  have ht' := hε.trans_le ht
  rcases le_total 12 |t| with hx | hx
  · refine (box_trivial t).trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg t),
      mul_le_mul_of_nonneg_right hc' (sq_nonneg t),sq_abs t]
  rw [box_exact (abs_pos.mp ht')]
  have hd := discount_strict.antitoneOn hε ht' ht
  unfold discount at hd
  have hl : c ≤ -Real.log (discount ε)/24 := min_le_right _ _
  have he : discount ε ≤ Real.exp (-c*t^2/6) := by
    rw [← Real.log_le_iff_le_exp h.1]
    have hu : t^2 ≤ 144 := by nlinarith [abs_nonneg t, sq_abs t]
    linarith only [mul_le_mul_of_nonneg_left hu hc.le,hl]
  change Real.sinh |t| / |t| * Real.exp (-(|t|^2/6)) ≤ discount ε at hd
  rw [sq_abs,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hd
  refine hd.trans ((mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end Transition
end Diagonal
