-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsGeometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open QuadraticMGF

variable {K : Set (V (n+1))} {α : V (n+1)} {s : V n}

theorem insert_cont (i : Fin (n+1)) (t : ℝ) : Continuous (insert i t) := by
  apply continuous_pi
  rw [i.forall_iff_succAbove]
  simp only [insert, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨continuous_const,fun k => continuous_apply k⟩

/-- The actual retained transverse set in rescaled cube coordinates. -/
def sectionQ (K : Set (V (n+1))) (s : V n) (i : Fin (n+1)) (t : ℝ) :=
  Q n ∩ (insert i t ∘ dil s) ⁻¹' K

theorem section_closed (hK : Body K) (s : V n) (i : Fin (n+1)) (t : ℝ) :
    IsClosed (sectionQ K s i t) :=
  (Q_body _).1.isClosed.inter
    (hK.1.isClosed.preimage ((insert_cont i t).comp (dil_cont s)))

theorem section_convex (hK : Body K) (s : V n) (i : Fin (n+1)) (t : ℝ) :
    Convex ℝ (sectionQ K s i t) := by
  refine (Q_body _).2.1.inter ?_
  intro x hx y hy a b ha hb hab
  change insert i t (dil s (a • x + b • y)) ∈ K
  have he : dil s (a • x + b • y) = a • dil s x + b • dil s y := by
    ext k
    simp only [dil,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hi : insert i t (a • dil s x + b • dil s y) =
      a • insert i t (dil s x) + b • insert i t (dil s y) := by
    simpa only [← add_mul, hab, one_mul, insert] using
      OneDim.Projection.combo i t t (dil s x) (dil s y) a b
  rw [he,hi]
  exact hK.2.1 hx hy ha hb hab

theorem section_image (hs : ∀ k, 0 < s k) (i : Fin (n+1)) (t : ℝ) (y : V n) :
    y ∈ dil s '' sectionQ K s i t ↔ insert i t y ∈ K ∧ ∀ k, |y k| ≤ s k := by
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    refine ⟨hk,fun k => ?_⟩
    rw [dil,abs_mul,abs_of_pos (hs k)]
    exact mul_le_of_le_one_right (hs k).le (hx k)
  rintro ⟨hk,hy⟩
  let x := fun k => y k / s k
  have he : dil s x = y := funext fun k => mul_div_cancel₀ _ (hs k).ne'
  refine ⟨x,⟨fun k => ?_,?_⟩,he⟩
  · unfold x
    rw [abs_div,abs_of_pos (hs k)]
    exact (div_le_one (hs k)).mpr (hy k)
  change insert i t (dil s x) ∈ K
  rwa [he]

theorem dil_integral (hs : ∀ k, 0 < s k) {S : Set (V n)} (hm : MeasurableSet S) (F : Density n) :
    (∫ y in dil s '' S, F y) = (∏ k, s k) * ∫ x in S, F (dil s x) := by
  let M := Matrix.diagonal s
  let L := M.mulVecLin.toContinuousLinearMap
  have he : dil s = fun x => L x := by
    ext y k
    simp [dil, L, M, Matrix.mulVec_diagonal]
  have hd : L.det = ∏ k, s k := by
    simp [L, M, LinearMap.det_toContinuousLinearMap, Matrix.det_diagonal]
  have hderiv : ∀ y ∈ S, HasFDerivWithinAt (dil s) L S y := by
    intro y _
    rw [he]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hi : Function.Injective (dil s) := fun _ _ h => funext fun k =>
    mul_left_cancel₀ (hs k).ne' (congrFun h k)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm hderiv hi.injOn F]
  simp only [hd, abs_of_pos (Finset.prod_pos (s:=Finset.univ) fun k _ => hs k), smul_eq_mul,
    integral_const_mul]

theorem piece_section (hK : Body K) (ha : ∀ k, 0 ≤ α k) (j : ℕ) (i : Fin (n+1))
    (t : ℝ) (F : Density (n+1)) :
    Affinity.marginal ((piece K α j i).indicator F) i t =
    (band α j i).indicator (fun u =>
      (∏ k, side α j i k) * ∫ x in sectionQ K (side α j i) i u,
        F (insert i u (dil (side α j i) x))) t := by
  let s := side α j i
  have hs (k) : 0 < s k := zero_lt_one.trans_le (side_bounds ha j i k).1
  by_cases ht : t ∈ band α j i
  · rw [indicator_of_mem ht]
    have hm := (section_closed hK s i t).measurableSet
    have hi : MeasurableSet (dil s '' sectionQ K s i t) :=
      (((Q_body _).1.of_isClosed_subset (section_closed hK s i t) inter_subset_left).image
        (dil_cont s)).measurableSet
    rw [← dil_integral hs hm (fun y => F (insert i t y)), ← integral_indicator hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have he : insert i t y ∈ piece K α j i ↔ y ∈ dil s '' sectionQ K s i t := by
      rw [mem_piece ha, section_image hs, and_iff_right ht]
    change (piece K α j i).indicator F (insert i t y) =
      (dil s '' sectionQ K s i t).indicator (fun y => F (insert i t y)) y
    by_cases hy : insert i t y ∈ piece K α j i
    · rw [indicator_of_mem hy,indicator_of_mem (he.mp hy)]
    rw [indicator_of_notMem hy,indicator_of_notMem (mt he.mpr hy)]
  rw [indicator_of_notMem ht]
  have hz (y : V n) : Affinity.sectionAt ((piece K α j i).indicator F) i t y = 0 :=
    indicator_of_notMem (fun h => ht ((mem_piece ha j i t y).mp h).1) _
  simp [Affinity.marginal,hz]

theorem section_mass (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hs : ∀ k, 0 < s k) (i : Fin (n+1)) (t : ℝ) :
    (∏ k, s k) * fraction (sectionQ K s i t) ≤
    2 * Affinity.marginal (uniform K) i t := by
  let S := sectionQ K s i t
  have hm := (section_closed hK s i t).measurableSet
  have he := dil_integral hs hm (Affinity.sectionAt (uniform K) i t)
  have hu : (∫ x in S, Affinity.sectionAt (uniform K) i t (dil s x)) =
      volume.real S * ((2:ℝ)^(n+1))⁻¹ := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_congr_fun hm fun x hx =>
      by
        have hh : (i.insertNth t (dil s x) : V (n+1)) ∈ K := hx.2
        rw [Affinity.sectionAt,uniform,indicator_of_mem hh,hv]
  obtain ⟨R,hf⟩ := body_bounded hK
  have ht := hf.slice i t
  have hle := setIntegral_le_integral (s := dil s '' S) ht.int (Eventually.of_forall ht.nn)
  rw [he,hu] at hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
  unfold fraction S
  rw [pow_succ,mul_inv_rev]
  exact le_of_eq (by ring)

/-- A uniform bound in transverse volume units costs exactly the width
on the original normalized shell piece. -/
theorem avg_piece (hK : Body K) (ha : ∀ k, 0 ≤ α k) (j : ℕ) (i : Fin (n+1))
    {F : Density (n+1)} (hf : Continuous F) {M : ℝ}
    (h : ∀ t ∈ band α j i, (∏ k, side α j i k) *
      avg (sectionQ K (side α j i) i t) (fun x => F (insert i t (dil (side α j i) x))) ≤ M) :
    avg (piece K α j i) F ≤ α i * M := by
  let B := band α j i
  let G := (piece K α j i).indicator F
  have hi : IntegrableOn F (piece K α j i) :=
    (hf.continuousOn.integrableOn_compact hK.1).mono_set (fun _ h => h.1.1.1)
  have hg : Integrable G := hi.integrable_indicator (piece_meas hK α j i)
  have hu : Integrable (Affinity.marginal G i) :=
    ((Affinity.split_integrable_iff _ i).mpr hg).integral_prod_left
  have ht : IntegrableOn (fun _ : ℝ => M/2) B :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set sdiff_subset
  have hl := integral_mono (hu.mul_const (((2:ℝ)^(n+1))⁻¹))
    (ht.integrable_indicator (band_meas α j i)) (by
      intro t
      change Affinity.marginal ((piece K α j i).indicator F) i t * _ ≤
        (band α j i).indicator (fun _ => M/2) t
      rw [piece_section hK ha]
      by_cases hb : t ∈ band α j i
      · rw [indicator_of_mem hb,indicator_of_mem hb,pow_succ,mul_inv_rev]
        have hh := h t hb
        unfold avg at hh
        linarith only [hh]
      rw [indicator_of_notMem hb, indicator_of_notMem hb,zero_mul])
  rw [integral_mul_const,integral_indicator (band_meas _ _ _),setIntegral_const,
    smul_eq_mul,band_volume ha] at hl
  rw [avg,← integral_indicator (piece_meas hK α j i),Affinity.integrate_split hg i]
  change (∫ t, Affinity.marginal G i t) * _ ≤ _
  exact hl.trans_eq (by ring)

end Diagonal.Match.Shells
