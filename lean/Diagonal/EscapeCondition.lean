-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeMoments
public import Diagonal.Frames
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Conditioning on the cube, including exact mass, mean, covariance,
trace and total variation identities. -/

def keep (f : Density n) (x : V n) : ℝ := (Q n).indicator f x / mass f (Q n)

theorem mass_eq (hf : IsLaw f) : mass f (Q n) = 1 - escape f := by
  have h := integral_add_compl (closedQ n).measurableSet hf.integrable
  rw [hf.mass] at h
  unfold mass escape
  linarith

theorem keep_cube (f : Density n) : OnCube (keep f) := by
  intro x hx
  simp [keep, hx]

theorem keep_nonneg (hf : IsLaw f) (x : V n) : 0 ≤ keep f x :=
  div_nonneg (indicator_nonneg (fun y _ => hf.nonneg y) x) (mass_nn hf _)

theorem keep_law (hf : IsLaw f) (hp : 0 < mass f (Q n)) : IsLaw (keep f) := by
  refine ⟨keep_nonneg hf, ?_, ?_, ?_⟩
  · unfold keep
    rw [integral_div, integral_indicator (closedQ n).measurableSet]
    exact div_self hp.ne'
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases le_or_gt y 0 with hy | hy
    · have h : keep f ⁻¹' Ici y = univ := eq_univ_of_forall fun x =>
        hy.trans (keep_nonneg hf x)
      rw [h]
      exact isClosed_univ
    have h : keep f ⁻¹' Ici y = Q n ∩ f ⁻¹' Ici (y * mass f (Q n)) := by
      ext x
      by_cases hx : x ∈ Q n
      · simp [keep, hx, le_div_iff₀ hp]
      simp [keep_cube f x hx, hx, hy.not_ge]
    rw [h]
    exact (closedQ n).inter ((upperSemicontinuous_iff_isClosed_preimage.mp hf.upper) _)
  · have h : {x | 0 < keep f x} = Q n ∩ {x | 0 < f x} := by
      ext x
      by_cases hx : x ∈ Q n <;> simp [keep, hx, lt_div_iff₀ hp]
    rw [h]
    refine ⟨(Q_body n).2.1.inter hf.concave.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := ((Q_body n).2.1.inter hf.concave.1) hx hy ha hb hab
    have l (w : V n) (hw : w ∈ Q n ∩ {x | 0 < f x}) :
        Real.log (keep f w) = Real.log (f w) - Real.log (mass f (Q n)) := by
      rw [keep, indicator_of_mem hw.1, Real.log_div (ne_of_gt hw.2) hp.ne']
    simp only [l x hx, l y hy, l _ hz, smul_eq_mul]
    have hlog := hf.concave.2 hx.2 hy.2 ha hb hab
    simp only [smul_eq_mul] at hlog
    linarith only [hlog, congrArg (fun c => c * Real.log (mass f (Q n))) hab]

theorem escape_le_tv (hf : IsLaw f) : escape f ≤ tv f (cube n) := by
  rw [tv_overlap hf (cube_isLaw n)]
  have h := integral_mono (show Integrable (fun x => min (f x) (cube n x)) from
      hf.integrable.inf (cube_isLaw n).integrable)
    (hf.integrable.indicator (closedQ n).measurableSet) (by
      intro x
      change min (f x) (cube n x) ≤ (Q n).indicator f x
      by_cases hx : x ∈ Q n
      · rw [indicator_of_mem hx]
        exact min_le_left _ _
      rw [indicator_of_notMem hx, cube_off_Q x hx]
      exact min_le_right _ _)
  rw [integral_indicator (closedQ n).measurableSet] at h
  change _ ≤ mass f (Q n) at h
  rw [mass_eq hf] at h
  linarith

theorem keep_tv (hf : IsLaw f) (hp : 0 < mass f (Q n)) : tv f (keep f) = escape f := by
  rw [tv_overlap hf (keep_law hf hp)]
  have h : (fun x => min (f x) (keep f x)) = (Q n).indicator f := by
    funext x
    by_cases hx : x ∈ Q n
    · rw [keep, indicator_of_mem hx, min_eq_left]
      exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (hf.nonneg x)
        ((mass_eq hf).le.trans (sub_le_self _ (escape_nn hf))))
    rw [keep_cube f x hx, indicator_of_notMem hx, min_eq_right (hf.nonneg x)]
  rw [h, integral_indicator (closedQ n).measurableSet]
  change 1 - mass f (Q n) = _
  rw [mass_eq hf]
  ring

theorem tv_triangle {g h : Density n} (hf : IsLaw f) (hg : IsLaw g) (hh : IsLaw h) :
    tv f h ≤ tv f g + tv g h := by
  have h1 : Integrable (fun x => |f x - g x|) := (hf.integrable.sub hg.integrable).abs
  have h2 : Integrable (fun x => |g x - h x|) := (hg.integrable.sub hh.integrable).abs
  unfold tv
  rw [← add_div, ← integral_add h1 h2]
  exact div_le_div_of_nonneg_right (integral_mono (hf.integrable.sub hh.integrable).abs
    (h1.add h2) (fun x => abs_sub_le _ _ _)) (by norm_num)

theorem d_le_tv (f : Density n) : d f ≤ tv f (cube n) := by
  have h := ciInf_le (f := fun A : Frame n => tv f (reference A))
    (show BddBelow (range (fun A : Frame n => tv f (reference A))) from
      ⟨0, forall_mem_range.mpr fun _ => tv_nonneg _ _⟩) (LinearEquiv.refl ℝ (V n))
  have hId : ⇑(LinearEquiv.refl ℝ (V n)) = id := rfl
  simpa [d, reference, cube, hId] using h

theorem keep_integral (hp : 0 < mass f (Q n)) (g : Density n) :
    mass f (Q n) * (∫ x, g x * keep f x) = ∫ x in Q n, g x * f x := by
  have h : (fun x => g x * keep f x) =
      (fun x => (Q n).indicator (fun y => g y * f y) x / mass f (Q n)) := by
    funext x
    by_cases hx : x ∈ Q n <;> simp [keep, hx, mul_div_assoc]
  rw [h, integral_div, integral_indicator (closedQ n).measurableSet, mul_div_cancel₀ _ hp.ne']

theorem keep_mean (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (hp : 0 < mass f (Q n)) (j : Fin n) :
    mass f (Q n) * mean (keep f) j = -moment f (Q n)ᶜ j := by
  have h := integral_add_compl (closedQ n).measurableSet (int_one hf hc hv j)
  change _ + moment f (Q n)ᶜ j = mean f j at h
  rw [show mean f = 0 from hc, Pi.zero_apply] at h
  exact (keep_integral hp (fun x => x j)).trans (eq_neg_of_add_eq_zero_left h)

theorem mixed_int (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (i j : Fin n) :
    Integrable (fun x => x i * x j * f x) := by
  have hm : Continuous (fun x : V n => x i * x j) := by fun_prop
  apply ((int_sq hc hv i).add (int_sq hc hv j)).mono'
    (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hf.nonneg x)
  nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]

def mixed (f : Density n) (s : Set (V n)) (i j : Fin n) : ℝ :=
  ∫ x in s, x i * x j * f x

theorem keep_cov (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (hp : 0 < mass f (Q n)) (i j : Fin n) :
    mass f (Q n) * cov (keep f) i j =
    cov f i j - mixed f (Q n)ᶜ i j - mass f (Q n) * mean (keep f) i * mean (keep f) j := by
  let m := mean (keep f)
  let s := Q n
  have hq (j : Fin n) : (∫ x in s, x j * f x) = mass f s * m j :=
    (keep_integral hp (fun x => x j)).symm
  have hmix : (∫ x in s, x i * x j * f x) = cov f i j - mixed f sᶜ i j := by
    have h := integral_add_compl (closedQ n).measurableSet (mixed_int hf hc hv i j)
    simpa [mixed, cov, show mean f = 0 from hc, s] using eq_sub_of_add_eq h
  change mass f s * (∫ x, (x i - m i) * (x j - m j) * keep f x) =
    cov f i j - mixed f sᶜ i j - mass f s * m i * m j
  rw [keep_integral hp (fun x => (x i - m i) * (x j - m j))]
  have he (x : V n) : (x i - m i) * (x j - m j) * f x =
      x i * x j * f x - m i * (x j * f x) - m j * (x i * f x) + m i * m j * f x := by ring
  simp_rw [he]
  have a := (mixed_int hf hc hv i j).integrableOn (s := s)
  have b := ((int_one hf hc hv j).const_mul (m i)).integrableOn (s := s)
  have c := ((int_one hf hc hv i).const_mul (m j)).integrableOn (s := s)
  have d' := (hf.integrable.const_mul (m i * m j)).integrableOn (s := s)
  rw [integral_add ((a.sub' b).sub' c) d', integral_sub (a.sub' b) c, integral_sub a b,
    integral_const_mul, integral_const_mul, integral_const_mul, hq, hq, hmix]
  unfold mass
  ring

theorem keep_Z (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (hp : 0 < mass f (Q n)) :
    mass f (Q n) * Z (keep f) =
      cost f (Q n)ᶜ + 3 * mass f (Q n) * len2 (mean (keep f)) := by
  have hd (i : Fin n) :
      mass f (Q n) * (1 - 3 * cov (keep f) i i) =
        3 * sqMom f (Q n)ᶜ i - mass f (Q n)ᶜ +
          3 * mass f (Q n) * mean (keep f) i ^ 2 := by
    have h := keep_cov hf hc hv hp i i
    rw [hv i] at h
    have hm : mass f (Q n) + mass f (Q n)ᶜ = 1 :=
      (integral_add_compl (closedQ n).measurableSet hf.integrable).trans hf.mass
    have he : sqMom f (Q n)ᶜ i = mixed f (Q n)ᶜ i i := by simp [sqMom, mixed, pow_two]
    rw [he]
    linarith
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd i)
  simpa only [Z, Matrix.trace, Matrix.diag_apply, cost, len2, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h

end Escape
end Diagonal
