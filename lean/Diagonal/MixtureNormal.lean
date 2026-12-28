-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MixtureLaplace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace Diagonal.GaussianRows.Mixture

/-! The normal law of a single row with a Gaussian weight on one coordinate. -/

def scale (t h : ℝ) : ℝ := (Real.sqrt (1 + (t / h)^2))⁻¹

lemma scale_pos (t h : ℝ) : 0 < scale t h := by unfold scale; positivity

lemma scale_le_one (t h : ℝ) : scale t h ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (t / h)])

private lemma density_scale (t h x : ℝ) :
    gaussianPDFReal 0 1 (scale t h * x) * kernel (t * (scale t h * x)) h =
      gaussianPDFReal 0 1 x := by
  have hs : (1 + (t / h)^2) * scale t h ^ 2 = 1 := by
    unfold scale
    rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, kernel, mul_assoc,
    ← Real.exp_add]
  congr 2
  linear_combination -x ^ 2 / 2 * hs

private lemma kernel_scale (t h : ℝ) (f : ℝ → ℂ) :
    (∫ x, (kernel (t * x) h : ℂ) * f x ∂gaussianReal 0 1) =
      (scale t h : ℂ) * ∫ x, f (scale t h * x) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  let g := fun x => gaussianPDFReal 0 1 x • ((kernel (t * x) h : ℂ) * f x)
  have he := Measure.integral_comp_mul_left g (scale t h)
  rw [abs_of_pos (inv_pos.mpr (scale_pos t h)), Complex.real_smul, Complex.ofReal_inv] at he
  have hs : (scale t h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos t h).ne'
  change (∫ x, g x) = _
  rw [← mul_inv_cancel_left₀ hs (∫ x, g x), ← he]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [g]
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, density_scale]

private def wave (u x : ℝ) := Complex.exp ((u : ℂ) * x * Complex.I)

private def phase (u v : ℝ) := Complex.exp (-(↑(u ^ 2 * v) : ℂ) / 2)

private lemma wave_scale (u r : ℝ) :
    (∫ x, wave u (r * x) ∂gaussianReal 0 1) = phase u (r ^ 2) := by
  have he (x : ℝ) : wave u (r * x) = wave (u * r) x := by
    simp [wave, mul_assoc]
  simp_rw [he]
  unfold wave phase
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp [mul_pow, neg_div]

variable {k : ℕ}

def tailSq (a : Fin k) (c : V k) := ∑ j ∈ Finset.univ.erase a, c j ^ 2

def variance (a : Fin k) (c : V k) (t h : ℝ) :=
  scale t h ^ 2 * c a ^ 2 + tailSq a c

lemma variance_nonneg (a : Fin k) (c : V k) (t h : ℝ) :
    0 ≤ variance a c t h := by unfold variance tailSq; positivity

def row (c : V k) (g : V k) := ∑ j, c j * g j

/-- Factor the transform over the independent coordinates. Only the
distinguished coordinate requires the density rescaling. -/
private lemma row_fourier (a : Fin k) (c : V k) (t h u : ℝ) :
    (∫ g, (kernel (t * g a) h : ℂ) * wave u (row c g) ∂normalVec k) =
      (scale t h : ℂ) * phase u (variance a c t h) := by
  let f := fun (i : Fin k) (x : ℝ) =>
    (if i = a then (kernel (t * x) h : ℂ) else 1) * wave u (c i * x)
  have he (g : V k) :
      (kernel (t * g a) h : ℂ) * wave u (row c g) = ∏ i, f i (g i) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true, row, wave, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  have ha : (∫ x, f a x ∂gaussianReal 0 1) =
      (scale t h : ℂ) * phase u (scale t h ^ 2 * c a ^ 2) := by
    simp only [f, ite_true]
    rw [kernel_scale t h (fun x => wave u (c a * x))]
    simp_rw [← mul_assoc, wave_scale, mul_pow, mul_comm (c a ^ 2)]
  have hj (j : Fin k) (hj : j ∈ Finset.univ.erase a) :
      (∫ x, f j x ∂gaussianReal 0 1) = phase u (c j ^ 2) := by
    simp only [f, ite_eq_right (Finset.mem_erase.mp hj).1, one_mul, wave_scale]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ha, Finset.prod_congr rfl hj]
  unfold phase variance tailSq
  rw [← Complex.exp_sum, mul_assoc, ← Complex.exp_add, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum]
  congr 2
  push_cast
  ring

private def weighted {X : Type*} [MeasurableSpace X] (μ : Measure X) (w f : X → ℝ) :=
  (μ.withDensity (fun x => ENNReal.ofReal (w x))).map f

private lemma weighted_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {w : X → ℝ} (hw : ∀ x, w x ≤ 1) (f : X → ℝ) :
    IsFiniteMeasure (weighted μ w f) := by
  have h : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≤ 1 := by
    refine (lintegral_mono (g := fun _ => (1 : ENNReal)) fun x => ?_).trans ?_
    · simpa using ENNReal.ofReal_le_ofReal (hw x)
    · simp
  let _ := isFiniteMeasure_withDensity (lt_of_le_of_lt h ENNReal.one_lt_top).ne
  unfold weighted
  infer_instance

private lemma weighted_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X)
    {w f : X → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hf : Measurable f)
    {g : ℝ → E} (hg : Continuous g) :
    (∫ y, g y ∂weighted μ w f) = ∫ x, w x • g (f x) ∂μ := by
  unfold weighted
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

/-- The Gaussian weight shrinks only coordinate a and multiplies the
total mass by the same factor. The formula includes variance zero. -/
theorem kernel_row (a : Fin k) (c : V k) (t h : ℝ) :
    (∫ g, |row c g| * kernel (t * g a) h ∂normalVec k) =
      mStar 0 * (scale t h * Real.sqrt (variance a c t h)) := by
  let w : V k → ℝ := fun g => kernel (t * g a) h
  let s : ℝ → ℝ := fun _ => scale t h
  let r := Real.sqrt (variance a c t h)
  let f := fun x => r * x
  have hw : Measurable w := by unfold w kernel; fun_prop
  have hn (g) : 0 ≤ w g := (kernel_pos _ _).le
  have hc : Measurable (row c) := by unfold row; fun_prop
  have hs : Measurable s := measurable_const
  have hp (x) : 0 ≤ s x := (scale_pos _ _).le
  have hf : Measurable f := by unfold f; fun_prop
  let _ : IsFiniteMeasure (weighted (normalVec k) w (row c)) :=
    weighted_finite (fun g => kernel_le_one _ _) _
  let _ : IsFiniteMeasure (weighted (gaussianReal 0 1) s f) :=
    weighted_finite (fun _ => scale_le_one _ _) _
  have he : weighted (normalVec k) w (row c) = weighted (gaussianReal 0 1) s f := by
    apply Measure.ext_of_charFun
    funext u
    have hu : Continuous (wave u) := by unfold wave; fun_prop
    rw [charFun_apply_real, charFun_apply_real]
    change (∫ y, wave u y ∂weighted (normalVec k) w (row c)) =
      ∫ y, wave u y ∂weighted (gaussianReal 0 1) s f
    rw [weighted_integral _ hw hn hc hu, weighted_integral _ hs hp hf hu]
    simp only [Complex.real_smul, w, s, f, row_fourier, integral_const_mul,
      wave_scale, r, Real.sq_sqrt (variance_nonneg _ _ _ _)]
  have htest := congrArg (fun μ : Measure ℝ => ∫ x, |x| ∂μ) he
  have habs : Continuous (fun x : ℝ => |x|) := continuous_abs
  change (∫ x, |x| ∂weighted (normalVec k) w (row c)) =
    ∫ x, |x| ∂weighted (gaussianReal 0 1) s f at htest
  rw [weighted_integral _ hw hn hc habs, weighted_integral _ hs hp hf habs] at htest
  simp only [smul_eq_mul, w, s, f, abs_mul, abs_of_nonneg (show 0 ≤ r by unfold r; positivity),
    integral_const_mul, mul_comm (kernel _ _)] at htest
  rw [htest]
  simp only [mStar, neg_zero, zero_mul, Real.exp_zero, mul_one, r]
  ring

end Diagonal.GaussianRows.Mixture
