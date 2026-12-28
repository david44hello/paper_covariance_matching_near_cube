-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Overlap
public import Diagonal.StripCore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ} {K : Set (V n)} {t : ℝ} {f : Density n}

theorem caps_body (n : ℕ) (ht : 0 < t) : SymmetricBody (twoCaps n t) := by
  let L : V n →ₗ[ℝ] ℝ := {
    toFun := diagProj
    map_add' := fun x y => by simp [diagProj, Finset.sum_add_distrib, add_div]
    map_smul' := fun c x => by
      simp [diagProj, ← Finset.mul_sum, mul_div_assoc] }
  exact StripProof.slab_body L ht

theorem linear_body (hK : SymmetricBody K) (A : Frame n) : SymmetricBody (A '' K) := by
  have ho : IsOpenMap A := A.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  refine ⟨⟨hK.1.1.image A.toContinuousLinearEquiv.continuous,
    hK.1.2.1.linear_image (A : V n →ₗ[ℝ] V n),
    (hK.1.2.2.image A).mono (interior_maximal (image_mono interior_subset)
      (ho _ isOpen_interior))⟩, ?_⟩
  have h : ∀ x ∈ A '' K, -x ∈ A '' K := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,(hK.2 x).mp hx,map_neg A x⟩
  exact fun x => ⟨h x, fun hx => by simpa using h _ hx⟩

theorem linear_image_density (K : Set (V n)) (A : Frame n) :
    uniform (A '' K) = transform A 0 (uniform K) := by
  have hv : volume (A '' K) =
      ENNReal.ofReal |(A : V n →ₗ[ℝ] V n).det| * volume K := by
    simpa using Measure.addHaar_image_linearMap (volume : Measure (V n))
      (A : V n →ₗ[ℝ] V n) K
  funext y
  have he : y ∈ A '' K ↔ A.symm y ∈ K := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun hy => ⟨_,hy,A.apply_symm_apply y⟩
  simp only [transform, sub_zero, uniform, Measure.real_def, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), mul_inv_rev, div_eq_mul_inv]
  by_cases hy : A.symm y ∈ K
  · rw [indicator_of_mem (he.mpr hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (mt he.mp hy), indicator_of_notMem hy, zero_mul]

theorem whitened (hK : Body K) (A : Frame n) (hp : (mat A).PosDef)
    (hA : mat A * ((3:ℝ) • cov (uniform K)) * mat A = 1) :
    Isotropic (uniform (A '' K)) := by
  have hc : cov (transform A 0 (uniform K)) =
      mat A * cov (uniform K) * (mat A).transpose :=
    (hK.isLaw.asLogLaw.affine A 0).2.1
  rw [Isotropic, linear_image_density, hc,
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq, ← Matrix.smul_mul,
    ← Matrix.mul_smul, hA]

theorem survival_escape (hf : IsLaw f) (hi : Isotropic f) :
    bestSurvival f = 1 - ec f := by
  let := hf.hasMatch
  let := orth_nonempty hf hi
  have hadd (A : Frame n) :
      survival f A + (∫ x in (A '' Q n)ᶜ, f x) = 1 :=
    (integral_add_compl (Envelope.img_meas A) hf.integrable).trans hf.mass
  apply le_antisymm
  · refine ciSup_le fun A => ?_
    have h : ec f ≤ ∫ x in (A.val '' Q n)ᶜ, f x :=
      ciInf_le (f := fun B : {B : Frame n // Matched f B} => ∫ x in (B.val '' Q n)ᶜ, f x)
        ⟨0, by rintro _ ⟨B,rfl⟩; exact integral_nonneg hf.nonneg⟩
        ⟨A.val,(matched_iff hi _).mpr A.property⟩
    linarith only [h,hadd A.val]
  · rw [sub_le_comm]
    refine le_ciInf fun A => ?_
    have h := survival_le_best hf A.val ((matched_iff hi _).mp A.property)
    linarith only [h,hadd A.val]

theorem cap_law {a t : ℕ → ℝ} {A : Basis} {f : Family} (h : TwoCapFamily a t A f) :
    UniformSymmetric f ∧
    ∀ᶠ n in atTop, IsLaw (f n) ∧ Isotropic (f n) ∧
      1 - dc (f n) = min 1 (Real.exp (G (f n) / 2)) * bestSurvival (f n) := by
  constructor
  · filter_upwards [h] with n hn
    exact ⟨_,linear_body (caps_body n hn.1) (A n),hn.2.2.2.2⟩
  filter_upwards [h] with n hn
  obtain ⟨ht,_,hp,hA,hf⟩ := hn
  rw [hf]
  have hk := caps_body n ht
  have hb := (linear_body hk (A n)).1
  have hi := whitened hk.1 _ hp hA
  exact ⟨hb.isLaw,hi,matched_overlap hb hi⟩

end Transition
end Diagonal
