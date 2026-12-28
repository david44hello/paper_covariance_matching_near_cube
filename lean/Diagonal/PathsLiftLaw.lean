-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftGeometry
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable {ι : Type}

def clip (x : ι → ℝ) : Transport.Box ι :=
  fun j => projIcc _ _ (by norm_num) (x j)

theorem cont_clip : Continuous (clip (ι := ι)) :=
  continuous_pi fun _ => continuous_projIcc.comp (continuous_apply _)

theorem clip_eq (x : Transport.Box ι) : clip (coords x) = x := by
  ext j
  exact congrArg Subtype.val (projIcc_of_mem _ (x j).property)

theorem coords_clip {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) : coords (clip x) = x := by
  funext j
  exact congrArg Subtype.val (projIcc_of_mem _ (abs_le.mp (hx j)))

variable [Fintype ι]

theorem realize {F : (ι → ℝ) → ℝ} (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hs : (∫ x, F x) = 1) (ho : ∀ x, F x ≠ 0 → ∀ j, |x j| ≤ 1) :
    ∃ A : Law ι, ∀ W : (ι → ℝ) → ℝ, Continuous W →
      expect A (fun y => W (coords y)) = ∫ x, W x * F x := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (F x))
  have hi := Integrable.of_integral_ne_zero (show (∫ x, F x) ≠ 0 by rw [hs]; norm_num)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),hs,ENNReal.ofReal_one]
  let P : ProbabilityMeasure (ι → ℝ) := ⟨μ,hμ⟩
  refine ⟨push P clip cont_clip.measurable,fun W hW => ?_⟩
  have hc : Continuous (fun y : Transport.Box ι => W (coords y)) :=
    hW.comp (continuous_pi fun j => continuous_coordinate j)
  rw [expect_push _ _ _ _ hc.measurable]
  change (∫ x, W (coords (clip x)) ∂μ) = _
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hn x),smul_eq_mul]
  by_cases hx : F x = 0
  · simp [hx]
  rw [coords_clip (ho x hx),mul_comm]

theorem represents_exists (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) {t : ℝ}
    (ht : 0 < marginal f i t) : ∃ A, Represents f i t A := by
  obtain ⟨hg,hc⟩ := cond_law hf ho i t ht
  obtain ⟨A,hA⟩ := realize hg.upper.measurable hg.nonneg hg.mass
    (fun x hx => Classical.byContradiction fun h => hx (hc x h))
  exact ⟨A,ht,hA⟩

def UniformOn (B : Set (ι → ℝ)) (A : Law ι) : Prop :=
  ∀ W : (ι → ℝ) → ℝ, Continuous W →
    expect A (fun y => W (coords y)) = (∫ x in B, W x) / volume.real B

theorem uniform_exists {B : Set (ι → ℝ)} (hm : MeasurableSet B)
    (hp : 0 < volume.real B) (hb : ∀ x ∈ B, ∀ j, |x j| ≤ 1) :
    ∃ A, UniformOn B A := by
  let F := B.indicator (fun _ => (volume.real B)⁻¹)
  have hi : (∫ x, F x) = 1 := by
    unfold F
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_inv_cancel₀ hp.ne']
  have hn (x) : 0 ≤ F x := indicator_nonneg (fun _ _ => by positivity) _
  have ho (x) (hx : F x ≠ 0) : ∀ j, |x j| ≤ 1 :=
    hb _ (Classical.byContradiction fun h => hx (indicator_of_notMem h _))
  obtain ⟨A,hA⟩ := realize (measurable_const.indicator hm) hn hi ho
  refine ⟨A, fun W hW => ?_⟩
  rw [hA W hW]
  have he : (fun x => W x * F x) = B.indicator (fun x => W x / volume.real B) := by
    ext x
    by_cases hx : x ∈ B <;> simp [F,hx,div_eq_mul_inv]
  rw [he,integral_indicator hm,integral_div]

end Diagonal.Paths.Lifting
