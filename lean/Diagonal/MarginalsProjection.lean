-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MarginalsSections
public import Diagonal.EscapeProjection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals
open Escape
variable {n m k : ℕ} {f : Density n}

/-! Measurable convex restrictions and arbitrary coordinate embeddings.
The closure changes only a Lebesgue-null set, so its use here has no
effect on any of the weighted integrals in `Projections`. -/

theorem restricted (hf : IsLaw f) {s : Set (V n)} (hc : Convex ℝ s) (hp : 0 < mass f s) :
    ∃ g : Density n, IsLaw g ∧ ∀ φ : Density n,
      (∫ x in s, φ x * f x) = mass f s * ∫ x, φ x * g x := by
  have hn : ∀ x, 0 ≤ (closure s).indicator f x := indicator_nonneg (fun _ _ => hf.nonneg _)
  have hu : UpperSemicontinuous ((closure s).indicator f) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases le_or_gt y 0 with hy | hy
    · rw [show (closure s).indicator f ⁻¹' Ici y = univ from
        eq_univ_of_forall fun x => hy.trans (hn x)]
      exact isClosed_univ
    have he : (closure s).indicator f ⁻¹' Ici y = closure s ∩ f ⁻¹' Ici y := by
      ext x
      by_cases hx : x ∈ closure s <;> simp [hx,hy.not_ge]
    rw [he]
    exact isClosed_closure.inter (hf.upper.isClosed_preimage _)
  have he : closure s =ᵐ[volume] s := by
    have h : ∀ᵐ x ∂volume, x ∉ frontier s := ae_iff.mpr (by simpa using hc.addHaar_frontier volume)
    filter_upwards [h] with x hx
    exact ⟨fun hcl => interior_subset (Classical.byContradiction fun h' => hx ⟨hcl,h'⟩),
      fun hmem => subset_closure hmem⟩
  have hm : (∫ x, (closure s).indicator f x) = mass f s := by
    rw [integral_indicator isClosed_closure.measurableSet]
    exact setIntegral_congr_set he
  refine ⟨_,normalize hn hu (cut_lc hc.closure hf.concave) hm hp,fun φ => ?_⟩
  have h (x) : φ x * ((closure s).indicator f x / mass f s) =
      (closure s).indicator (fun x => φ x * f x) x / mass f s := by
    by_cases hx : x ∈ closure s <;> simp [hx,mul_div_assoc]
  simp_rw [h]
  rw [integral_div,integral_indicator isClosed_closure.measurableSet,mul_div_cancel₀ _ hp.ne']
  exact setIntegral_congr_set he.symm

theorem complete (ι : Fin m ↪ Fin n) :
    ∃ (k : ℕ) (e : Fin m ⊕ Fin k ≃ Fin n), ∀ i, e (.inl i) = ι i := by
  classical
  let e := Equiv.ofInjective ι ι.injective
  let d := Fintype.equivFin ((range ι)ᶜ : Set (Fin n))
  exact ⟨_,(Equiv.sumCongr e d.symm).trans (Equiv.Set.sumCompl (range ι)),fun _ => rfl⟩

def join (e : Fin m ⊕ Fin k ≃ Fin n) (p : V m × V k) : V n :=
  fun i => Sum.elim p.1 p.2 (e.symm i)

theorem join_measure (e : Fin m ⊕ Fin k ≃ Fin n) :
    MeasurePreserving (join e) (volume.prod volume) volume := by
  have h := (volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin k => ℝ))
  exact h

theorem join_chart (e : Fin m ⊕ Fin k ≃ Fin n) : Chart (join e) := by
  constructor
  · apply continuous_pi
    intro i
    unfold join
    cases e.symm i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  · intro x z
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa [join] using norm_le_pi_norm (join e (x,z)) (e (.inr j))
  intro p q a b
  ext i
  simp only [join,Pi.add_apply,Pi.smul_apply]
  cases e.symm i <;> rfl

theorem projections : Escape.Projections := by
  intro n m f hf s _ hc hp ι
  obtain ⟨g,hg,h⟩ := restricted hf hc hp
  obtain ⟨k,e,he⟩ := complete ι
  refine ⟨_,(join_chart e).law hg (join_measure e),fun φ hφ => ?_⟩
  rw [h (fun x => φ (x ∘ ι))]
  congr 1
  refine (join_chart e).push hg (join_measure e) (P := fun x => x ∘ ι)
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) ?_ φ hφ
  intro x z
  ext i
  simp [join,← he]

end Diagonal.Marginals
