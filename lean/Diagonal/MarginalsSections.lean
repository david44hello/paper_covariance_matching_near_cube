-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MarginalsPush
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals
open Real Escape
open Affinity (sectionAt marginal)
variable {n : ℕ} {f : Density n}

/-- Normalization preserves the actual point values up to the common scalar. -/
theorem normalize (hn : ∀ x, 0 ≤ f x) (hu : UpperSemicontinuous f) (hc : LC f)
    {m : ℝ} (hm : (∫ x, f x) = m) (hp : 0 < m) : IsLaw (fun x => f x / m) := by
  have pos (x) : 0 < f x / m ↔ 0 < f x := by rw [lt_div_iff₀ hp,zero_mul]
  refine ⟨fun x => div_nonneg (hn _) hp.le,by rw [integral_div,hm,div_self hp.ne'],?_,?_,?_⟩
  · intro x a ha
    filter_upwards [hu x _ ((div_lt_iff₀ hp).mp ha)] with y hy
    exact (div_lt_iff₀ hp).mpr hy
  · exact fun _ hx _ hy _ _ ha hb hab =>
      (pos _).mpr (hc.1 ((pos _).mp hx) ((pos _).mp hy) ha hb hab)
  intro x hx y hy a b ha hb hab
  have hx' := (pos _).mp hx
  have hy' := (pos _).mp hy
  have hz : 0 < f (a • x + b • y) := hc.1 hx' hy' ha hb hab
  have h := hc.2 hx' hy' ha hb hab
  simp only [smul_eq_mul,log_div hx'.ne' hp.ne',log_div hy'.ne' hp.ne',log_div hz.ne' hp.ne'] at h ⊢
  linarith only [h,congrArg (fun r => r * log m) hab]

theorem tilt_law (hf : IsLaw f) (u : V n → ℝ) (hu : Continuous u)
    (hl : ∀ x y (a b : ℝ), u (a • x + b • y) = a * u x + b * u y)
    {m : ℝ} (hm : (∫ x, exp (u x) * f x) = m) (hp : 0 < m) :
    IsLaw (fun x => exp (u x) * f x / m) := by
  have pos (x) : 0 < exp (u x) * f x ↔ 0 < f x := mul_pos_iff_of_pos_left (exp_pos _)
  refine normalize (fun x => mul_nonneg (exp_pos _).le (hf.nonneg _)) ?_ ?_ hm hp
  · intro x a ha
    have ha' := (lt_div_iff₀' (exp_pos (u x))).mpr ha
    obtain ⟨c,hc,hc'⟩ := exists_between ha'
    have hcont : Continuous (fun y => a / exp (u y)) :=
      continuous_const.div (Real.continuous_exp.comp hu) (fun _ => (exp_pos _).ne')
    filter_upwards [hf.upper x c hc, hcont.continuousAt.eventually (lt_mem_nhds hc')] with y h h'
    exact (lt_div_iff₀' (exp_pos _)).mp (h.trans h')
  refine ⟨fun _ hx _ hy _ _ ha hb hab =>
    (pos _).mpr (hf.concave.1 ((pos _).mp hx) ((pos _).mp hy) ha hb hab),?_⟩
  intro x hx y hy a b ha hb hab
  have hx' := (pos _).mp hx
  have hy' := (pos _).mp hy
  have hz : 0 < f (a • x + b • y) := hf.concave.1 hx' hy' ha hb hab
  have h := hf.concave.2 hx' hy' ha hb hab
  simp only [smul_eq_mul,log_mul (exp_pos _).ne' hx'.ne',log_mul (exp_pos _).ne' hy'.ne',
    log_mul (exp_pos _).ne' hz.ne',log_exp,hl] at h ⊢
  linarith only [h]

variable {F : Density (n+1)}

def fiber (F : Density (n+1)) (i : Fin (n+1)) (t : ℝ) : Measure (V (n+1)) :=
  Measure.map (fun z : V n => insert i (t,z))
    (volume.withDensity fun z => ENNReal.ofReal (sectionAt F i t z))

theorem fiber_formula (hf : IsLaw F) (i : Fin (n+1)) (t : ℝ)
    (φ : Density (n+1)) (hφ : Measurable φ) :
    ((∫ x, φ x ∂fiber F i t) = marginal (fun x => φ x * F x) i t) ∧
    (Integrable φ (fiber F i t) ↔ Integrable (sectionAt (fun x => φ x * F x) i t)) := by
  have h : Measurable (fun z : V n => insert i (t,z)) :=
    ((insert_chart i).cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable (sectionAt F i t) := hf.upper.measurable.comp h
  have hn (z) : 0 ≤ sectionAt F i t z := hf.nonneg _
  unfold fiber
  constructor
  · rw [integral_map_of_stronglyMeasurable h hφ.stronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm]
    rfl
  rw [integrable_map_measure hφ.aestronglyMeasurable h.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm]
  rfl

theorem disintegrate (hf : IsLaw F) (i : Fin (n+1))
    (φ : Density (n+1)) (hφ : Measurable φ) (hi : Integrable (fun x => φ x * F x))
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ x in {x | x i ∈ s}, φ x * F x) = ∫ t in s, ∫ x, φ x ∂fiber F i t := by
  have he : MeasurableSet {x : V (n+1) | x i ∈ s} := hs.preimage (measurable_pi_apply i)
  simp_rw [fun t => (fiber_formula hf i t φ hφ).1]
  rw [← integral_indicator he,Affinity.integrate_split (hi.indicator he) i,← integral_indicator hs]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ s <;> simp [sectionAt,marginal,indicator,ht]

theorem midpoint {q : ℝ → ℝ} (hn : ∀ t, 0 ≤ q t) (hc : LC q) (t s : ℝ) :
    q t * q s ≤ q ((t+s)/2) ^ 2 := by
  rcases (hn t).eq_or_lt with h | ht
  · rw [← h,zero_mul]; exact sq_nonneg _
  rcases (hn s).eq_or_lt with h | hs
  · rw [← h,mul_zero]; exact sq_nonneg _
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have hz := hc.1 ht hs h h (by norm_num)
  have hl := hc.2 ht hs h h (by norm_num)
  change 0 < q _ at hz
  simp only [smul_eq_mul] at hz hl
  rw [show (t+s)/2 = 1/2*t+1/2*s by ring]
  apply (log_le_log_iff (mul_pos ht hs) (pow_pos hz 2)).mp
  rw [log_mul ht.ne' hs.ne',log_pow]
  norm_num
  linarith

/-- Any finite positive exponential normalization gives integrability on
*every* fiber. The pushforward measure itself does not depend on the tilt. -/
theorem tilt_fibers (hf : IsLaw F) (i : Fin (n+1)) (u : V (n+1) → ℝ) (hu : Continuous u)
    (hl : ∀ x y (a b : ℝ), u (a • x + b • y) = a * u x + b * u y)
    (hp : 0 < ∫ x, exp (u x) * F x) :
    (∀ t, Integrable (fun x => exp (u x)) (fiber F i t)) ∧
    ∀ t s, tilted (fiber F i) u t * tilted (fiber F i) u s ≤
      tilted (fiber F i) u ((t+s)/2) ^ 2 := by
  let m := ∫ x, exp (u x) * F x
  let g := fun x => exp (u x) * F x / m
  have hg : IsLaw g := tilt_law hf u hu hl rfl hp
  have h (x) : m * g x = exp (u x) * F x := mul_div_cancel₀ _ hp.ne'
  have he (t) : tilted (fiber F i) u t = m * marginal g i t := by
    rw [tilted,(fiber_formula hf i t (fun x => exp (u x)) (Real.continuous_exp.comp hu).measurable).1,marginal,marginal,← integral_const_mul]
    simp only [sectionAt,h]
  constructor
  · intro t
    rw [(fiber_formula hf i t (fun x => exp (u x)) (Real.continuous_exp.comp hu).measurable).2]
    exact ((coord_int hg i t).const_mul m).congr (.of_forall fun z => h (i.insertNth t z))
  intro t s
  rw [he,he,he,mul_pow,mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left (midpoint (Affinity.marginal_nonneg hg i) (coord_lc hg i) t s)
    (sq_nonneg _)

theorem raw (hf : IsLaw F) (hop : Op F 1) {B : ℝ} (hB : 1000 ≤ B) (i : Fin (n+1)) :
    RawSections F i (marginal F i) B := by
  have one (t : ℝ) := fiber_formula hf i t (fun _ => (1:ℝ)) measurable_const
  simp only [one_mul] at one
  refine ⟨fiber F i,disintegrate hf i,fun t => (one t).2.mpr (coord_int hf i t),
    fun t => (one t).1,?_⟩
  intro v hv
  refine tilt_fibers hf i (Escape.slope B v) (by unfold Escape.slope proj; fun_prop) ?_
    (mgf_bound hf hop (lines hf) hB v hv).1
  intro x y a b
  simp only [Escape.slope,proj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,add_div,← mul_div_assoc,Finset.mul_sum]
  simp only [mul_left_comm a,mul_left_comm b]

end Diagonal.Marginals
