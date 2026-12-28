-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripPair
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
open scoped ENNReal
variable {n : ℕ}

/-- Input (u,w) consists of the average and the half-difference. -/
def squareMap : V 2 →ₗ[ℝ] V 2 :=
  (!![(1:ℝ), 1; 1, -1]).mulVecLin

lemma squareMap_det : squareMap.det = -2 := by
  norm_num [squareMap, Matrix.det_fin_two]

lemma squareMap_coord (x : V 2) :
    squareMap x 0 = x 0+x 1 ∧ squareMap x 1 = x 0-x 1 := by
  simp [squareMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma squareMap_measure :
    MeasurePreserving squareMap ((2:ℝ≥0∞) • volume) volume := by
  have h : squareMap.det ≠ 0 := by rw [squareMap_det]; norm_num
  refine ⟨squareMap.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_smul, Real.map_linearMap_volume_pi_eq_smul_volume_pi h, squareMap_det,
    smul_smul]
  · rw [abs_inv, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num [ENNReal.mul_inv_cancel]
  · exact squareMap.continuous_of_finiteDimensional.aemeasurable

/-- The second selected coordinate is i.succAbove k. This indexes all distinct
ordered pairs and makes insertion of the other coordinates canonical. -/
def fill (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool) (z : V 2 × V n) : V (n+2) :=
  i.insertNth (z.1 0 + z.1 1) (k.insertNth (orient (!s) (z.1 0 - z.1 1)) z.2)

variable (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)

lemma fill_measure :
    MeasurePreserving (fill i k s) ((2:ℝ≥0∞) • volume) volume := by
  have he := (volume_preserving_piFinTwo (fun _ => ℝ)).comp squareMap_measure
  have hp := he.prod (MeasurePreserving.id (volume : Measure (V n)))
  rw [Measure.prod_smul_left] at hp
  have h₁ := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  have h₂ := (volume_preserving_piFinSuccAbove (fun _ => ℝ) k).symm _
  have hs : MeasurePreserving (orient (!s)) volume volume := by
    cases s
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_neg _
  have h₂' := h₂.comp (hs.prod (MeasurePreserving.id (volume : Measure (V n))))
  have hm := h₁.comp (((MeasurePreserving.id (volume : Measure ℝ)).prod h₂').comp
    (volume_preserving_prodAssoc.comp hp))
  convert hm using 1
  funext z
  unfold fill
  change _ = (i.insertNth (squareMap z.1 0) (k.insertNth (orient (!s) (squareMap z.1 1)) z.2) : V (n+2))
  rw [(squareMap_coord z.1).1, (squareMap_coord z.1).2]

/-- In the notation of §9, q is the integral over the free coordinates of
the relative density multiplied by p. The factor 4 accounts for the square
when the input f is expressed in the shared Lebesgue convention. -/
def diamondQ (f : Density (n+2)) (p : ℝ) : Density 2 :=
  fun y => 4*p * ∫ z, f (fill i k s (y,z))

lemma integrable_fill {f : Density (n+2)} (hf : Integrable f) :
    Integrable (f ∘ fill i k s) (volume.prod volume) := by
  have hi := (fill_measure i k s).integrable_comp_of_integrable hf
  exact (integrable_smul_measure (by norm_num) (by norm_num)).mp hi

lemma diamondQ_int {f : Density (n+2)} (hf : Integrable f) (p : ℝ) :
    Integrable (diamondQ i k s f p) :=
  (integrable_fill i k s hf).integral_prod_left.const_mul (4*p)

lemma diamondQ_integral {f : Density (n+2)} (hf : Integrable f) (p : ℝ) :
    (∫ y, diamondQ i k s f p y) = 2*p * ∫ x, f x := by
  have hm := fill_measure i k s
  have he : (∫ x, f x) = ∫ z, (f ∘ fill i k s) z ∂(2:ℝ≥0∞) • volume := by
    conv_lhs => rw [← hm.map_eq]
    rw [integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)]
    rfl
  rw [he, integral_smul_measure, Measure.volume_eq_prod, integral_prod _ (integrable_fill i k s hf)]
  unfold diamondQ
  rw [integral_const_mul]
  simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofNat]
  ring

def diamond : Set (V 2) := {y | |y 0| + |y 1| ≤ 1}
def diamondStrip (p : ℝ) : Set (V 2) := diamond ∩ {y | |y 1| ≤ radius p}

lemma fill_cube (y : V 2) (z : V n) :
    fill i k s (y,z) ∈ Q (n+2) ↔ y ∈ diamond ∧ z ∈ Q n := by
  simp only [Q, diamond, mem_ofPred_eq, fill, i.forall_iff_succAbove,
    i.insertNth_apply_same, i.insertNth_apply_succAbove, k.forall_iff_succAbove,
    k.insertNth_apply_same, k.insertNth_apply_succAbove, ← and_assoc]
  refine and_congr_left' ?_
  have ho : ∀ a, |orient (!s) a| = |a| := by cases s <;> simp [orient]
  rw [ho, abs_le, abs_le]
  simp only [abs_eq_max_neg]
  grind

lemma fill_strip (p : ℝ) (y : V 2) (z : V n) :
    fill i k s (y,z) ∈ strip p i (i.succAbove k) s ↔ y ∈ diamondStrip p ∧ z ∈ Q n := by
  simp only [strip, mem_inter_iff, fill_cube, diamondStrip, mem_ofPred_eq]
  have hw : fill i k s (y,z) i + (if s then fill i k s (y,z) (i.succAbove k) else -fill i k s (y,z) (i.succAbove k)) = 2*y 1 := by
    cases s <;> simp [fill, orient] <;> ring
  rw [hw, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  tauto

lemma diamondQ_uniform {K : Set (V (n+2))} {D : Set (V 2)} {p : ℝ} (hp : 0 < p)
    (hv : volume.real K = p * 2^(n+2))
    (hK : ∀ y z, fill i k s (y,z) ∈ K ↔ y ∈ D ∧ z ∈ Q n) :
    diamondQ i k s (uniform K) p = D.indicator (fun _ => 1) := by
  ext y
  unfold diamondQ
  by_cases hy : y ∈ D
  · have hh : ∀ z, uniform K (fill i k s (y,z)) =
        (Q n).indicator (fun _ => (volume.real K)⁻¹) z := by
      intro z
      by_cases hz : z ∈ Q n
      · rw [uniform, indicator_of_mem ((hK _ _).mpr ⟨hy,hz⟩), indicator_of_mem hz]
      · rw [uniform, indicator_of_notMem (mt (hK _ _).mp (fun h => hz h.2)), indicator_of_notMem hz]
    simp_rw [hh]
    rw [integral_indicator_const _ (box_compact n).measurableSet,
      smul_eq_mul, box_volume, hv, indicator_of_mem hy, pow_add]
    field_simp
    ring
  · have hh : ∀ z, uniform K (fill i k s (y,z)) = 0 := by
      intro z
      rw [uniform, indicator_of_notMem (mt (hK _ _).mp (fun h => hy h.1))]
    simp [hh, hy]

lemma diamondQ_model {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    diamondQ i k s (uniform (strip p i (i.succAbove k) s)) p =
      (diamondStrip p).indicator (fun _ => 1) :=
  diamondQ_uniform i k s hp (model hp hp' (Fin.succAbove_ne _ _).symm s).1 (fill_strip i k s p)

theorem diamondQ_mass {f : Density (n+2)} (hf : IsLaw f) (p : ℝ) :
    (∫ y, diamondQ i k s f p y) = 2*p := by
  rw [diamondQ_integral i k s hf.integrable, hf.mass, mul_one]

lemma diamondQ_peak {f : Density (n+2)} {p : ℝ} (hf : IsLaw f) (hp : 0 < p)
    (hpeak : Peak f p) :
    ∀ᵐ y, 0 ≤ diamondQ i k s f p y ∧
      diamondQ i k s f p y ≤ diamond.indicator (fun _ => 1) y := by
  have h := (fill_measure i k s).quasiMeasurePreserving.ae hpeak
  rw [Measure.ae_ennreal_smul_measure_eq (by norm_num), Measure.volume_eq_prod] at h
  have hcube : diamondQ i k s (cube (n+2)) 1 = diamond.indicator (fun _ => 1) :=
    diamondQ_uniform i k s (by norm_num) (by rw [box_volume, one_mul]) (fill_cube i k s)
  rw [← hcube]
  filter_upwards [Measure.ae_ae_of_ae_prod h,
    (integrable_fill i k s hf.integrable).prod_right_ae,
    (integrable_fill i k s (cube_isLaw _).integrable).prod_right_ae] with y hy h₁ h₂
  have hm : p * (∫ z, f (fill i k s (y,z))) ≤ ∫ z, cube (n+2) (fill i k s (y,z)) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (h₁.const_mul _) h₂
    filter_upwards [hy] with z hz
    exact (le_div_iff₀' hp).mp hz
  unfold diamondQ
  exact ⟨mul_nonneg (by positivity) (integral_nonneg fun _ => hf.nonneg _), by linarith⟩

lemma diamondQ_event {f : Density (n+2)} (ho : OnCube f) (p : ℝ) :
    diamondQ i k s ((strip p i (i.succAbove k) s).indicator f) p =
    (diamondStrip p).indicator (diamondQ i k s f p) := by
  ext y
  by_cases hy : y ∈ diamondStrip p
  · rw [indicator_of_mem hy]
    unfold diamondQ
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only
    by_cases hz : z ∈ Q n
    · rw [indicator_of_mem ((fill_strip i k s p _ _).mpr ⟨hy,hz⟩)]
    · have hx := mt (fill_cube i k s y z).mp (fun h => hz h.2)
      rw [indicator_of_notMem (mt (fill_strip i k s p y z).mp (fun h => hz h.2)), ho _ hx]
  · rw [indicator_of_notMem hy]
    have hh : ∀ z, (strip p i (i.succAbove k) s).indicator f (fill i k s (y,z)) = 0 :=
      fun z => indicator_of_notMem (mt (fill_strip i k s p _ _).mp (fun h => hy h.1)) _
    simp [diamondQ, hh]

/-- Equation (stripsTV). The right hand side is the full loss in the
two-dimensional diamond, with Lebesgue area in the (u,w) variables. -/
theorem diamondQ_tv {f : Density (n+2)} {p : ℝ} (hf : IsLaw f) (ho : OnCube f)
    (hp : 0 < p) (hp' : p < 1) (hk : Peak f p) :
    2*p * tv f (uniform (strip p i (i.succAbove k) s)) =
      ∫ y, max ((diamondStrip p).indicator (fun _ => (1:ℝ)) y - diamondQ i k s f p y) 0 := by
  let D := strip p i (i.succAbove k) s
  have hij : i ≠ i.succAbove k := (Fin.succAbove_ne _ _).symm
  have hd : Body D := strip_body hp hp' _ _ _
  have hi := hf.integrable.indicator hd.1.measurableSet
  have he : (fun y => max ((diamondStrip p).indicator (fun _ => (1:ℝ)) y -
      diamondQ i k s f p y) 0) =ᵐ[volume]
      (fun y => diamondQ i k s (uniform D) p y - diamondQ i k s (D.indicator f) p y) := by
    unfold D
    rw [diamondQ_event i k s ho p, diamondQ_model i k s hp hp']
    filter_upwards [diamondQ_peak i k s hf hp hk] with y hy
    by_cases hm : y ∈ diamondStrip p
    · rw [indicator_of_mem hm, indicator_of_mem hm, max_eq_left]
      have hle := hy.2
      rw [indicator_of_mem hm.1] at hle
      exact sub_nonneg.mpr hle
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_right (sub_nonpos.mpr hy.1),
        sub_zero]
  rw [integral_congr_ae he,
    integral_sub (diamondQ_int i k s hd.isLaw.integrable p) (diamondQ_int i k s hi p),
    diamondQ_mass i k s hd.isLaw, diamondQ_integral i k s hi p,
    integral_indicator hd.1.measurableSet, peak_strip_tv hf hk hp hp' hij s]
  unfold D
  ring

end StripProof
end Diagonal
