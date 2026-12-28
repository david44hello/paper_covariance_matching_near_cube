-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Frames
public import Diagonal.MatchEstimates
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

open LogConcaveEntropy278.Affine (transform mat det_ne_zero integral_transform)

variable {f g : Density n}

theorem even_centered (h : EvenLaw f) : Centered f := by
  funext i
  change (∫ x, x i * f x) = 0
  have he := integral_neg_eq_self (fun x : V n => x i * f x) volume
  unfold EvenLaw at h
  simp only [h, Pi.neg_apply, neg_mul, integral_neg] at he
  linarith

theorem map_law (A : Frame n) (hf : IsLaw f) : IsLaw (transform A 0 f) := by
  let D := |(A : V n →ₗ[ℝ] V n).det|
  have hd : 0 < D := abs_pos.mpr (det_ne_zero A)
  have he (x) : transform A 0 f x = f (A.symm x) / D := by simp [transform, D]
  have hp (x) : 0 < transform A 0 f x ↔ 0 < f (A.symm x) := by
    rw [he, lt_div_iff₀ hd, zero_mul]
  have ec : Convex ℝ {x | 0 < transform A 0 f x} := by
    intro x hx y hy a b ha hb hab
    apply (hp _).mpr
    rw [map_add, map_smul, map_smul]
    exact hf.concave.1 ((hp _).mp hx) ((hp _).mp hy) ha hb hab
  refine ⟨fun x => by rw [he]; exact div_nonneg (hf.nonneg _) hd.le,
    (integral_transform _ _ _).trans hf.mass, ?_, ec, ?_⟩
  · intro x y hy
    change transform A 0 f x < y at hy
    rw [he, div_lt_iff₀ hd] at hy
    have hh := hf.upper.comp A.symm.toContinuousLinearEquiv.continuous
    filter_upwards [hh x _ hy] with z hz
    change transform A 0 f z < y
    rw [he, div_lt_iff₀ hd]
    exact hz
  · intro x hx y hy a b ha hb hab
    have hc := hf.concave.2 ((hp _).mp hx) ((hp _).mp hy) ha hb hab
    have hlog (z) (hz : 0 < transform A 0 f z) :
        Real.log (transform A 0 f z) = Real.log (f (A.symm z)) - Real.log D := by
      rw [he, Real.log_div ((hp _).mp hz).ne' hd.ne']
    simp only [smul_eq_mul] at hc ⊢
    rw [hlog _ hx, hlog _ hy, hlog _ (ec hx hy ha hb hab), map_add, map_smul, map_smul]
    linarith [congrArg (fun r => r * Real.log D) hab]

theorem map_centered (A : Frame n) (hf : IsLaw f) (hc : Centered f) :
    Centered (transform A 0 f) := by
  have he : mean (transform A 0 f) = A (mean f) + 0 :=
    LogConcaveEntropy278.Affine.mean_transform A 0 hf.asLogLaw.law hf.finiteMoments
  rw [show mean f = 0 from hc, map_zero, add_zero] at he
  exact he

theorem map_tv (A : Frame n) (f g : Density n) :
    tv (transform A 0 f) (transform A 0 g) = tv f g := by
  have he : (fun x => |transform A 0 f x - transform A 0 g x|) =
      transform A 0 (fun x => |f x - g x|) := by
    funext x
    simp [transform, ← sub_div, abs_div]
  unfold tv
  rw [he, integral_transform]

theorem map_cancel (A : Frame n) (f : Density n) :
    transform A 0 (transform A.symm 0 f) = f := by
  funext x
  simp only [transform, sub_zero, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    A.det_coe_symm, abs_inv, div_inv_eq_mul]
  exact mul_div_cancel_right₀ _ (abs_pos.mpr (det_ne_zero A)).ne'

theorem map_ref (A B : Frame n) :
    transform A 0 (reference B) = reference (B.trans A) := by
  rw [reference_transform, reference_transform]
  have he : ((B.trans A) : V n →ₗ[ℝ] V n) =
      (A : V n →ₗ[ℝ] V n).comp (B : V n →ₗ[ℝ] V n) := rfl
  funext x
  simp only [transform, he, LinearMap.det_comp, abs_mul, sub_zero,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem map_matched (A B : Frame n) (hf : IsLaw f)
    (h : Matched (transform A.symm 0 f) B) : Matched f (B.trans A) := by
  have he : cov (transform A 0 (reference B)) =
      mat A * cov (reference B) * (mat A).transpose :=
    ((reference_isLaw B).asLogLaw.affine A 0).2.1
  have hg : cov (transform A 0 (transform A.symm 0 f)) =
      mat A * cov (transform A.symm 0 f) * (mat A).transpose :=
    ((map_law A.symm hf).asLogLaw.affine A 0).2.1
  rw [map_cancel] at hg
  unfold Matched at *
  rw [← map_ref, he, h, ← hg]

/-- The matrix square root estimate by positivity on each column of B-I. -/
theorem sqrt_contraction {B : Mat n} (hB : B.PosSemidef) :
    frob (B - 1) ≤ frob (B * B - 1) := by
  let X := B - 1
  have he : B * B - 1 = X + B * X := by
    unfold X
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [he]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ((X + B * X) i j)^2)]
  apply Finset.sum_le_sum
  intro j _
  have hp := hB.dotProduct_mulVec_nonneg (fun i => X i j)
  have hp' : 0 ≤ ∑ i, X i j * (B * X) i j := by
    simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply] using hp
  have he' (i) : ((X + B * X) i j) ^ 2 =
      (B - 1) i j ^ 2 + 2 * (X i j * (B * X) i j) + (B * X) i j ^ 2 := by
    rw [Matrix.add_apply]
    change (X i j + _) ^ 2 = X i j ^ 2 + _ + _
    ring
  simp only [he', Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

open scoped MatrixOrder in
theorem match_by_sqrt (hf : IsLaw f) :
    ∃ B : Frame n, Matched f B ∧ frob (mat B - 1) ≤ covError f := by
  let M := (3 : ℝ) • cov f
  have hp : M.PosDef := hf.cov_posDef.smul (by norm_num : (0:ℝ) < 3)
  have hm : 0 ≤ M := by
    change (M-0).PosSemidef
    rw [sub_zero]
    exact hp.posSemidef
  let X := CFC.sqrt M
  have hx : 0 ≤ X := CFC.sqrt_nonneg _
  have hX : X.PosSemidef := by
    change (X-0).PosSemidef at hx
    rwa [sub_zero] at hx
  have he : X*X = M := CFC.sqrt_mul_sqrt_self _ hm
  have hu : IsUnit X := by
    apply ((Commute.refl X).isUnit_mul_iff.mp ?_).1
    rw [he]
    exact hp.isUnit
  let B := X.toLinearEquiv' hu.invertible
  have hb : mat B = X := Matrix.toMatrix'_mulVecLin X
  refine ⟨B, ?_, ?_⟩
  · unfold Matched
    apply smul_right_injective (Mat n) (by norm_num : (3 : ℝ) ≠ 0)
    change (3 : ℝ) • cov (reference B) = (3 : ℝ) • cov f
    rw [reference_cov, hb, (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian).eq]
    exact he
  · rw [hb]
    have h := sqrt_contraction hX
    rw [he] at h
    exact h

theorem tv_triangle (hf : IsLaw f) (hg : IsLaw g) {u : Density n} (hu : IsLaw u) :
    tv f u ≤ tv f g + tv g u := by
  have hi : Integrable (fun x => |f x - u x|) := (hf.integrable.sub hu.integrable).abs
  have hj : Integrable (fun x => |f x - g x|) := (hf.integrable.sub hg.integrable).abs
  have hk : Integrable (fun x => |g x - u x|) := (hg.integrable.sub hu.integrable).abs
  unfold tv
  rw [← add_div, ← integral_add hj hk]
  exact div_le_div_of_nonneg_right (integral_mono hi (hj.add hk)
    (fun x => abs_sub_le (f x) (g x) (u x))) (by norm_num)

/-- Upper half of the reference row estimate from LocalTV, Lemma 9.2. -/
def RowEstimate (R : ℝ) : Prop := ∀ {m : ℕ}, 1 ≤ m → ∀ B : Frame m,
  tv (cube m) (reference B) ≤ R * ∑ i, Real.sqrt (∑ j, (mat B - 1) i j ^ 2)

theorem correct_frame {R : ℝ} (hR : 0 < R) (hrow : RowEstimate R) (hn : 1 ≤ n)
    (hf : IsLaw f) (A : Frame n) :
    dc f ≤ tv f (reference A) +
      R * (Real.sqrt n * covError (transform A.symm 0 f)) := by
  let g := transform A.symm 0 f
  have hg : IsLaw g := map_law A.symm hf
  obtain ⟨B, hm, hb⟩ := match_by_sqrt hg
  let D : {D : Frame n // Matched f D} := ⟨B.trans A, map_matched A B hf hm⟩
  have hl : dc f ≤ tv f (reference D.val) :=
    ciInf_le (show BddBelow (range (fun D : {D : Frame n // Matched f D} =>
      tv f (reference D.val))) from ⟨0, by rintro _ ⟨d, rfl⟩; exact tv_nonneg _ _⟩) D
  have hc : tv g (cube n) = tv f (reference A) := by
    rw [← map_tv A, ← reference_transform]
    unfold g
    rw [map_cancel]
  have ht : tv g (reference B) = tv f (reference D.val) := by
    rw [← map_tv A, map_ref]
    unfold g
    rw [map_cancel]
  refine hl.trans (ht.ge.trans ((tv_triangle hg (cube_isLaw n) (reference_isLaw B)).trans ?_))
  rw [hc]
  apply add_le_add_right
  exact (hrow hn B).trans (mul_le_mul_of_nonneg_left ((row_cost _).trans
    (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))) hR.le)

theorem d_nonnegative (f : Density n) : 0 ≤ d f := by
  let : Nonempty (Frame n) := ⟨LinearEquiv.refl ℝ _⟩
  exact le_ciInf (fun A => tv_nonneg _ _)

theorem d_le_reference (f : Density n) (A : Frame n) : d f ≤ tv f (reference A) := by
  unfold d
  exact ciInf_le (show BddBelow (range fun A : Frame n => tv f (reference A)) from
    ⟨0, by rintro _ ⟨B, rfl⟩; exact tv_nonneg _ _⟩) A

theorem d_le_dc (hf : IsLaw f) : d f ≤ dc f := by
  let := hf.hasMatch
  exact le_ciInf (fun A => d_le_reference f A.val)

theorem dc_le_one (hf : IsLaw f) : dc f ≤ 1 := by
  obtain ⟨A⟩ := hf.hasMatch
  unfold dc
  exact (ciInf_le (show BddBelow (range fun A : {A : Frame n // Matched f A} =>
    tv f (reference A.val)) from ⟨0, by rintro _ ⟨B, rfl⟩; exact tv_nonneg _ _⟩) A).trans
    (tv_le_one hf (reference_isLaw _))

theorem d_le_one (hf : IsLaw f) : d f ≤ 1 := (d_le_dc hf).trans (dc_le_one hf)

theorem ec_nonnegative (hf : IsLaw f) : 0 ≤ ec f := by
  let := hf.hasMatch
  exact le_ciInf (fun A => integral_nonneg hf.nonneg)

theorem measurable_frame (A : Frame n) : MeasurableSet (A '' Q n) :=
  ((Q_body n).1.image A.toContinuousLinearEquiv.continuous).measurableSet

theorem escape_reference (hf : IsLaw f) (A : Frame n) :
    (∫ x in (A '' Q n)ᶜ, f x) ≤ tv f (reference A) := by
  have hm := measurable_frame A
  have hg := reference_isLaw A
  have hl : (∫ x, min (f x) (reference A x)) ≤ ∫ x in A '' Q n, f x := by
    rw [← integral_indicator hm]
    apply integral_mono (hf.integrable.inf hg.integrable) (hf.integrable.indicator hm)
    intro x
    by_cases h : x ∈ A '' Q n
    · rw [indicator_of_mem h]
      exact min_le_left _ _
    · rw [indicator_of_notMem h]
      exact (min_le_right _ _).trans_eq (by simp [reference, uniform, h])
  rw [tv_overlap hf hg]
  have hi := integral_add_compl hm hf.integrable
  rw [hf.mass] at hi
  linarith

theorem ec_le_dc (hf : IsLaw f) : ec f ≤ dc f := by
  let := hf.hasMatch
  apply le_ciInf
  intro A
  refine le_trans ?_ (escape_reference hf A.val)
  unfold ec
  exact ciInf_le (show BddBelow (range fun B : {A : Frame n // Matched f A} =>
    ∫ x in (B.val '' Q n)ᶜ, f x) from
      ⟨0, by rintro _ ⟨B, rfl⟩; exact integral_nonneg hf.nonneg⟩) A

/-- Local upper bounds pass to the infimum without an attaining frame, including d=0. -/
theorem pass_inf {ι : Type*} [Nonempty ι] {u : ι → ℝ} {F : ℝ → ℝ} {t D : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Continuous F) (hd : iInf u < D)
    (h : ∀ i, u i < D → t ≤ F (u i)) : t ≤ F (iInf u) := by
  by_contra! hh
  have he : {x | F x < t ∧ x < D} ∈ 𝓝 (iInf u) :=
    (hc.continuousAt.eventually (gt_mem_nhds hh)).and (gt_mem_nhds hd)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (show iInf u < iInf u + ε by linarith)
  have hb : iInf u ≤ u i :=
    ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hu j⟩ i
  have hm : u i ∈ Metric.ball (iInf u) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith
  exact (hsub hm).1.not_ge (h i (hsub hm).2)

theorem approx_inf {F : ℝ → ℝ} {D : ℝ} (hc : Continuous F) (hd : d f < D)
    (h : ∀ A : Frame n, tv f (reference A) < D → dc f ≤ F (tv f (reference A))) :
    dc f ≤ F (d f) := by
  let : Nonempty (Frame n) := ⟨LinearEquiv.refl ℝ _⟩
  exact pass_inf (u := fun A : Frame n => tv f (reference A)) (fun _ => tv_nonneg _ _) hc hd h

theorem tv_pull (A : Frame n) :
    tv (transform A.symm 0 f) (cube n) = tv f (reference A) := by
  rw [← map_tv A, ← reference_transform, map_cancel]

theorem escape_pull (A : Frame n) :
    escape (transform A.symm 0 f) = ∫ x in (A '' Q n)ᶜ, f x := by
  let F := (Q n)ᶜ.indicator (fun _ => (1 : ℝ))
  have he (g : Density n) : (fun y => F y * g y) = (Q n)ᶜ.indicator g := by
    ext y
    by_cases hy : y ∈ Q n <;> simp [F, hy]
  have ht : (fun x => F (A.symm x + 0) * f x) = (A '' Q n)ᶜ.indicator f := by
    ext x
    have he' : x ∈ A '' Q n ↔ A.symm x ∈ Q n := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · exact fun h => ⟨_, h, A.apply_symm_apply x⟩
    by_cases hx : A.symm x ∈ Q n <;> simp [F, he', hx]
  have hi := LogConcaveEntropy278.Affine.integral_mul_transform A.symm 0 f F
  rw [he, ht, integral_indicator (Q_body n).1.measurableSet.compl,
    integral_indicator (measurable_frame A).compl] at hi
  exact hi

theorem isotropic_pull {A : Frame n} (hf : IsLaw f) (hm : Matched f A) :
    Isotropic (transform A.symm 0 f) := by
  have e (g : Density n) (hg : IsLaw g) :
      cov (transform A.symm 0 g) = mat A.symm * cov g * (mat A.symm).transpose :=
    (hg.asLogLaw.affine A.symm 0).2.1
  have h : transform A.symm 0 (reference A) = cube n := by
    rw [reference_transform]
    exact map_cancel A.symm _
  unfold Matched at hm
  unfold Isotropic
  rw [e f hf, ← hm, ← e _ (reference_isLaw A), h, cube_cov]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Comparison in the paragraph before Theorem 11.1. -/
theorem compare_escape {C : ℝ}
    (h : ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      Isotropic g → tv g (cube m) ≤ C * escape g)
    (hn : 1 ≤ n) (hf : IsLaw f) (hc : Centered f) :
    ec f ≤ dc f ∧ dc f ≤ C * ec f := by
  let := hf.hasMatch
  let S := fun A : {A : Frame n // Matched f A} => ∫ x in (A.val '' Q n)ᶜ, f x
  refine ⟨ec_le_dc hf, pass_inf (u := S) (F := fun t => C * t)
    (fun _ => integral_nonneg hf.nonneg) (continuous_const.mul continuous_id)
    (show iInf S < iInf S + 1 by linarith) ?_⟩
  intro A _
  have ht := h hn (map_law A.val.symm hf) (map_centered A.val.symm hf hc)
    (isotropic_pull hf A.property)
  rw [tv_pull, escape_pull] at ht
  exact (ciInf_le (show BddBelow (range fun A : {A : Frame n // Matched f A} =>
    tv f (reference A.val)) from ⟨0, by rintro _ ⟨B, rfl⟩; exact tv_nonneg _ _⟩) A).trans ht

end Match
end Diagonal

