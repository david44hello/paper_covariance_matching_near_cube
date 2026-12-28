-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Box
public import Diagonal.Imported.LogConcaveEntropy278.LogConcave

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

variable {n : ℕ} {f : Density n}

theorem IsLaw.asLogLaw (hf : IsLaw f) : LogConcaveEntropy278.LogLaw f :=
  ⟨hf.nonneg, hf.mass, hf.upper, hf.concave⟩

theorem IsLaw.cov_posDef (hf : IsLaw f) : (cov f).PosDef :=
  hf.asLogLaw.positive_covariance

theorem IsLaw.finiteMoments (hf : IsLaw f) :
    ∀ i, Integrable (fun x => x i ^ 2 * f x) :=
  hf.asLogLaw.moments

theorem IsLaw.finiteEntropy (hf : IsLaw f) :
    Integrable (fun x => f x * Real.log (f x)) :=
  hf.asLogLaw.law.logInt

open LogConcaveEntropy278.Affine in
theorem gap_frame (hf : IsLaw f) (A : Frame n) (b : V n) :
    G (transform A b f) = G f := by
  simpa only [LogConcaveEntropy278.cubeGap, LogConcaveEntropy278.gap,
    LogConcaveEntropy278.entropy, Fintype.card_fin] using! (hf.asLogLaw.affine A b).2.2

theorem reference_isLaw (A : Frame n) : IsLaw (reference A) := by
  have hb := Q_body n
  have hcont := A.toContinuousLinearEquiv.continuous
  refine Body.isLaw ⟨hb.1.image hcont, hb.2.1.linear_image (A : V n →ₗ[ℝ] V n), ?_⟩
  have ho : IsOpenMap A := A.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  exact (hb.2.2.image A).mono (interior_maximal (image_mono interior_subset) (ho _ isOpen_interior))

open LogConcaveEntropy278.Affine in
theorem reference_transform (A : Frame n) : reference A = transform A 0 (cube n) := by
  have hv : volume (A '' Q n) =
      ENNReal.ofReal |(A : V n →ₗ[ℝ] V n).det| * volume (Q n) := by
    simpa using Measure.addHaar_image_linearMap (volume : Measure (V n))
      (A : V n →ₗ[ℝ] V n) (Q n)
  funext y
  have he : y ∈ A '' Q n ↔ A.symm y ∈ Q n := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun hy => ⟨_,hy,A.apply_symm_apply y⟩
  simp only [reference, cube, transform, sub_zero, uniform, Measure.real_def, hv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), mul_inv_rev, div_eq_mul_inv]
  by_cases hy : A.symm y ∈ Q n
  · rw [indicator_of_mem (he.mpr hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (mt he.mp hy), indicator_of_notMem hy, zero_mul]

open LogConcaveEntropy278.Affine in
theorem reference_cov (A : Frame n) :
    (3 : ℝ) • cov (reference A) = mat A * (mat A).transpose := by
  have h : cov (reference A) = mat A * cov (cube n) * (mat A).transpose := by
    rw [reference_transform]
    exact ((cube_isLaw n).asLogLaw.affine A 0).2.1
  have hI : (3 : ℝ) • cov (cube n) = 1 := by
    rw [cube_cov]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, ← Matrix.smul_mul, ← Matrix.mul_smul, hI, Matrix.mul_one]

open scoped MatrixOrder in
open LogConcaveEntropy278.Affine in
theorem IsLaw.hasMatch (hf : IsLaw f) : Nonempty {A : Frame n // Matched f A} := by
  let M := (3 : ℝ) • cov f
  have hp : M.PosDef := hf.cov_posDef.smul (by norm_num : (0:ℝ) < 3)
  have hm : 0 ≤ M := by
    change (M-0).PosSemidef
    rw [sub_zero]
    exact hp.posSemidef
  let B := CFC.sqrt M
  have hb : 0 ≤ B := CFC.sqrt_nonneg _
  have hB : B.PosSemidef := by
    change (B-0).PosSemidef at hb
    rwa [sub_zero] at hb
  have hBB : B*B = M := CFC.sqrt_mul_sqrt_self _ hm
  have hu : IsUnit B := by
    apply ((Commute.refl B).isUnit_mul_iff.mp ?_).1
    rw [hBB]
    exact hp.isUnit
  let A := B.toLinearEquiv' hu.invertible
  have ha : mat A = B := Matrix.toMatrix'_mulVecLin B
  refine ⟨A, ?_⟩
  unfold Matched
  apply smul_right_injective (Matrix (Fin n) (Fin n) ℝ) (by norm_num : (3 : ℝ) ≠ 0)
  change (3 : ℝ) • cov (reference A) = (3 : ℝ) • cov f
  rw [reference_cov, ha, (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq]
  exact hBB

end Diagonal
