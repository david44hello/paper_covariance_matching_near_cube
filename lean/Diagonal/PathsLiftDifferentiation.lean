-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftWeak
public import Diagonal.PathsLiftDiff
public import Diagonal.PathsKernel
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable {a b l r : ℝ} {I J : Set ℝ}

/-- Keep the masses on a slightly larger half-open interval. This
allows atoms at either endpoint of the chord itself. -/
theorem dense_expand (ho : IsOpen J) (hab : a < b) (hsub : Icc a b ⊆ J)
    {T : Set ℝ} (hd : Dense T) :
    ∃ l r, l ∈ T ∧ r ∈ T ∧ l < a ∧ b < r ∧ Icc l r ⊆ J := by
  obtain ⟨δ,hδ,h1⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hsub ⟨le_rfl,hab.le⟩))
  obtain ⟨ε,hε,h2⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hsub ⟨hab.le,le_rfl⟩))
  obtain ⟨l,hl,hla⟩ := hd.exists_between (show a-δ < a by linarith)
  obtain ⟨r,hr,hbr⟩ := hd.exists_between (show b < b+ε by linarith)
  refine ⟨l,r,hl,hr,hla.2,hbr.1,?_⟩
  intro x hx
  rcases le_total x a with h|h
  · apply h1
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hx.1,hla.1]
  rcases le_total x b with h'|h'
  · exact hsub ⟨h,h'⟩
  apply h2
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h')]
  linarith [hx.2,hbr.2]

theorem restricted_finite (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (l r : ℝ) :
    IsFiniteMeasure (μ.restrict (Ioc l r)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact Intervals.finite μ l r

theorem ac_restrict {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : ∀ᵐ t ∂volume.restrict I, g t = (μ.rnDeriv volume t).toReal)
    (h1 : Icc a b ⊆ Ioc l r) (h2 : Ioc l r ⊆ I) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      g t = ((μ.restrict (Ioc l r)).rnDeriv volume t).toReal := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_mono (Measure.restrict_mono (h1.trans h2) le_rfl) hg,
    ae_restrict_of_ae (μ.rnDeriv_restrict volume measurableSet_Ioc)] with t ht h he
  rw [he,indicator_of_mem (h1 ht),h]

theorem closed_ac_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : ∀ᵐ t ∂volume.restrict (Icc a b), g t = (μ.rnDeriv volume t).toReal)
    {D : Set ℝ} (hD : IsClosed D) :
    (∫ t in D, speed g t ^ 2 ∂volume.restrict (Icc a b)) ≤ μ.real D := by
  rw [Measure.restrict_restrict hD.measurableSet]
  have he : (fun t => speed g t ^ 2) =ᵐ[volume.restrict (D ∩ Icc a b)]
      (fun t => (μ.rnDeriv volume t).toReal) := by
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hg] with t ht
    rw [speed,ht,Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [integral_congr_ae he, integral_toReal (μ.measurable_rnDeriv volume).aemeasurable
    (ae_restrict_of_ae (μ.rnDeriv_lt_top volume))]
  exact ENNReal.toReal_mono (measure_ne_top μ D)
    ((Measure.setLIntegral_rnDeriv_le (μ := μ) (ν := volume) _).trans
      (measure_mono inter_subset_left))

theorem data_of_potentials {Ik : ℕ → Set ℝ} {V g : ℝ → ℝ} {U G : ℕ → ℝ → ℝ}
    (hab : a < b) (ho : IsOpen J) (hsub : Icc a b ⊆ J) (hI : J ⊆ I)
    (hIk : ∀ k, J ⊆ Ik k) (hv : Curvature I V g) (hu : ∀ k, Curvature (Ik k) (U k) (G k))
    (ht : ∀ t ∈ J, Tendsto (fun k => U k t) atTop (𝓝 (V t))) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      Nonempty (CurvatureData (volume.restrict (Icc a b)) ν G g) := by
  obtain ⟨μ,hμ,hm,hg⟩ := hv.2.2
  choose ν hν hn hG using fun k => (hu k).2.2
  obtain ⟨T,hd,he⟩ := interval_convergence ho hI hIk hv.1 (fun k => (hu k).1) ht hm hn
  obtain ⟨l,r,hl,hr,hla,hbr,hJ⟩ := dense_expand ho hab hsub hd
  have h1 : Icc a b ⊆ Ioc l r := fun _ h => ⟨hla.trans_le h.1,h.2.trans hbr.le⟩
  have h2 : Ioc l r ⊆ J := Ioc_subset_Icc_self.trans hJ
  have ha : a ∈ J := hsub ⟨le_rfl,hab.le⟩
  have hb : b ∈ J := hsub ⟨hab.le,le_rfl⟩
  have h3 (k) := ac_mass (hu k) (hIk k ha) (hIk k hb) hab.le
  have h4 : IsFiniteMeasure (μ.restrict (Ioc l r)) := restricted_finite μ _ _
  have h5 (k) : IsFiniteMeasure ((ν k).restrict (Ioc l r)) := restricted_finite _ _ _
  refine ⟨μ.restrict (Ioc l r), h4, ⟨{
    approx := fun k => (ν k).restrict (Ioc l r)
    finite := h5
    weak := ?_
    ac := fun k _ hD => closed_ac_bound (ac_restrict (hG k) h1 (h2.trans (hIk k))) hD
    integrable := fun k => (h3 k).1
    square_integrable := fun k => (h3 k).2.1
    limit_integrable := (ac_mass hv (hI ha) (hI hb) hab.le).1
    cell := Dyadic.cell a b
    closed := fun _ _ => isClosed_Icc
    width := fun d i => (Dyadic.width hab d i).symm ▸ Dyadic.mesh_pos hab d
    partition := Dyadic.partition hab
    overlap := Dyadic.overlap hab
    differentiation := ?_
  }⟩⟩
  · intro F hF _
    exact Intervals.weak hd (by linarith : l < r) hl hr
      (fun _ hx hxt _ hy hyt hxy => he _ (hJ hx) hxt _ (hJ hy) hyt hxy) hF
  filter_upwards [Dyadic.differentiate hab (μ.restrict (Ioc l r)),
    ac_restrict hg h1 (h2.trans hI)] with x hx h
  rw [h]
  exact hx

end Diagonal.Paths.Lifting

namespace Diagonal.Paths

/-- Weak curvature convergence and dyadic recovery for every lift
satisfying the neighborhood convergence in the §3 interface. -/
theorem differentiation : Differentiation := by
  intro m f i R S a b hab _ _ D
  obtain ⟨J,ho,hsub,hI,hIk,ht⟩ := D.neighborhood
  exact Lifting.data_of_potentials hab ho hsub hI hIk S.curve
    (fun k => (D.family k).curvature) ht

end Diagonal.Paths
