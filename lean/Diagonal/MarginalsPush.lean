-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MarginalsPL
public import Diagonal.EscapeMGF
public import Diagonal.MatchAffine
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals
open Real Escape
variable {n k : ℕ} {f : Density n}

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [SigmaFinite (volume : Measure X)]
  {T : X × V k → V n} {P : V n → X}

/-- Fubini with an arbitrary measurable test. The two weighted tests have
equivalent integrability, so both Bochner integrals agree even off L¹. -/
theorem Chart.push (ht : Chart T) (hf : IsLaw f)
    (hm : MeasurePreserving T (volume.prod volume) volume)
    (hp : Measurable P) (he : ∀ x z, P (T (x,z)) = x)
    (φ : X → ℝ) (hφ : Measurable φ) :
    (∫ y, φ (P y) * f y) = ∫ x, φ x * profile f T x := by
  let G := fun y => φ (P y) * f y
  let H := fun p : X × V k => φ p.1 * f (T p)
  have hG : Measurable G := (hφ.comp hp).mul hf.upper.measurable
  have hH : H = G ∘ T := by
    ext ⟨x,z⟩
    simp only [H,G,Function.comp_apply,he]
  have hmeas : Measurable H := by rw [hH]; exact hG.comp hm.measurable
  have eq : (∫ y, G y) = ∫ p, H p ∂volume.prod volume := by
    rw [hH]
    simp only [Function.comp_apply]
    rw [← integral_map_of_stronglyMeasurable hm.measurable hG.stronglyMeasurable,hm.map_eq]
  refine eq.trans ?_
  by_cases hI : Integrable H (volume.prod volume)
  · rw [integral_prod _ hI]
    simp only [H,profile,integral_const_mul]
  rw [integral_undef hI,integral_undef]
  intro hi
  apply hI
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    ⟨.of_forall fun x => ((ht.sectionAt hf x).int.const_mul (φ x)),?_⟩
  have hnorm (x : X) : (∫ z, ‖H (x,z)‖) = ‖φ x * profile f T x‖ := by
    simp only [H, norm_mul, Real.norm_of_nonneg (hf.nonneg _),integral_const_mul,
      Real.norm_of_nonneg (show 0 ≤ profile f T x from integral_nonneg fun _ => hf.nonneg _)]
    rfl
  simp_rw [hnorm]
  exact hi.norm

theorem Chart.law {m : ℕ} {U : V m × V k → V n} (ht : Chart U) (hf : IsLaw f)
    (hm : MeasurePreserving U (volume.prod volume) volume) : IsLaw (profile f U) := by
  refine ⟨fun x => integral_nonneg fun z => hf.nonneg _,?_,
    profile_upper hf ht.cont ht.dom,ht.lc hf⟩
  have hI := hm.integrable_comp_of_integrable hf.integrable
  have he := integral_map_of_stronglyMeasurable (μ := volume.prod volume)
    hm.measurable hf.upper.measurable.stronglyMeasurable
  rw [hm.map_eq,hf.mass] at he
  exact (integral_prod _ hI).symm.trans he.symm

end

open Affinity (sectionAt marginal)

def insert (i : Fin (n+1)) (p : ℝ × V n) : V (n+1) := i.insertNth p.1 p.2

theorem insert_chart (i : Fin (n+1)) : Chart (insert i) := by
  constructor
  · apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨continuous_fst, fun j => (continuous_apply j).comp continuous_snd⟩
  · intro x z
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa [insert] using norm_le_pi_norm (insert i (x,z)) (i.succAbove j)
  · intro p q a b
    exact OneDim.Projection.combo i _ _ _ _ _ _

theorem insert_measure (i : Fin (n+1)) :
    MeasurePreserving (insert i) (volume.prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _

variable {F : Density (n+1)}

theorem coord (hf : IsLaw F) (i : Fin (n+1)) : Coord F i (marginal F i) :=
  (insert_chart i).push hf (insert_measure i) (measurable_pi_apply i)
    (fun _ _ => Fin.insertNth_apply_same _ _ _)

theorem coord_int (hf : IsLaw F) (i : Fin (n+1)) (t : ℝ) : Integrable (sectionAt F i t) :=
  ((insert_chart i).sectionAt hf t).int

theorem coord_upper (hf : IsLaw F) (i : Fin (n+1)) : UpperSemicontinuous (marginal F i) :=
  profile_upper hf (insert_chart i).cont (insert_chart i).dom

theorem coord_lc (hf : IsLaw F) (i : Fin (n+1)) : LC (marginal F i) :=
  (insert_chart i).lc hf

/-- Replace one nonzero pivot coordinate by the desired linear functional. -/
theorem frame (v : V n) (hv : 0 < len2 v) :
    ∃ (A : Frame n) (i : Fin n), ∀ x, A x i = proj v x / sqrt (len2 v) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    simp [len2,h] at hv
  let L : V n →ₗ[ℝ] V n := {
    toFun := fun x j => if j = i then proj v x / sqrt (len2 v) else x j
    map_add' := by
      intro x y
      ext j
      by_cases hj : j = i <;> simp [hj,proj,mul_add,Finset.sum_add_distrib,add_div]
    map_smul' := by
      intro c x
      ext j
      by_cases hj : j = i
      · simp only [hj,ite_true,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,proj,
          ← mul_div_assoc, Finset.mul_sum, mul_left_comm c]
      · simp [hj] }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have h (j) (hj : j ≠ i) : x j = 0 := by simpa [L,hj] using congrFun hx j
    have hp : proj v x / sqrt (len2 v) = 0 := by simpa [L] using congrFun hx i
    have hz := (div_eq_zero_iff.mp hp).resolve_right (sqrt_pos.mpr hv).ne'
    unfold proj at hz
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [h j hj,mul_zero])
      (by simp)] at hz
    ext j
    by_cases hj : j = i
    · subst j; exact (mul_eq_zero.mp hz).resolve_left hi
    exact h j hj
  exact ⟨LinearEquiv.ofInjectiveEndo L hinj,i,fun x => by simp [L]⟩

theorem lines (hf : IsLaw f) : Lines f := by
  intro v hv
  obtain ⟨A,i,he⟩ := frame v hv
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let g := LogConcaveEntropy278.Affine.transform A 0 f
    have hg : IsLaw g := Match.map_law A hf
    refine ⟨marginal g i,(coord_upper hg i).measurable,Affinity.marginal_nonneg hg i,
      coord_lc hg i,?_,?_⟩
    · have h := ((Affinity.split_integrable_iff _ i).mpr (hg.finiteMoments i)).integral_prod_left
      simpa only [marginal,sectionAt,Fin.insertNth_apply_same,integral_const_mul] using h
    intro φ hφ
    rw [← coord hg i φ hφ]
    simpa only [add_zero,he] using
      (LogConcaveEntropy278.Affine.integral_mul_transform A 0 f (fun x => φ (x i))).symm

end Diagonal.Marginals
