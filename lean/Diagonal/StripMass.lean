-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripDistance
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
open PeakProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

lemma projected_complement (i j : Fin (n+2)) (s : Bool) (p : ℝ) {x : V (n+2)} (hx : x ∈ Q (n+2)) :
    x ∈ (strip p i j s)ᶜ ↔ pairMap i j s x ∈ core (1-radius p) ×ˢ (core (radius p))ᶜ := by
  have hv : |pairCoord i j (!s) x| + |pairCoord i j s x| ≤ 1 := by
    have hi := abs_le.mp (hx i)
    have hj := abs_le.mp (hx j)
    cases s <;> simp only [pairCoord, orient, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false, abs_eq_max_neg] <;> grind
  have hw : x ∈ strip p i j s ↔ |pairCoord i j s x| ≤ radius p := by
    simp only [strip, mem_inter_iff, hx, true_and, mem_ofPred_eq, pairCoord, orient,
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    rw [mul_comm (radius p)]
  simp only [mem_compl_iff, hw, pairMap, mem_prod, core, mem_Icc, ← abs_le]
  exact ⟨fun h => ⟨by linarith, h⟩, And.right⟩

theorem sectionQ_excess (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    2*p * tv f (uniform (strip p i (i.succAbove k) s)) =
      ∫ u in core (1-radius p), excess (sectionQ i k s f p) (radius p) u := by
  let E := core (1-radius p) ×ˢ (core (radius p))ᶜ
  let D := strip p i (i.succAbove k) s
  have hm : MeasurableSet E := measurableSet_Icc.prod measurableSet_Icc.compl
  have hd : MeasurableSet D := (strip_body hp hp' _ _ _).1.measurableSet
  have hg : Measurable (pairMap i (i.succAbove k) s) := by
    unfold pairMap pairCoord
    cases s <;> simp [orient] <;> fun_prop
  have he : (∫ x in Dᶜ, f x) = ∫ x in pairMap i (i.succAbove k) s ⁻¹' E, f x := by
    rw [← integral_indicator hd.compl, ← integral_indicator (hm.preimage hg)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Q (n+2)
    · have hh : x ∈ Dᶜ ↔ x ∈ pairMap i (i.succAbove k) s ⁻¹' E :=
        projected_complement _ _ _ _ hx
      by_cases h : x ∈ Dᶜ
      · rw [indicator_of_mem h, indicator_of_mem (hh.mp h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hh.mpr h)]
    · simp [Set.indicator, ho x hx]
  have hz : tv f (uniform D) = ∫ x in Dᶜ, f x := by
    rw [peak_strip_tv hf hk hp hp' (Fin.succAbove_ne _ _).symm s]
    exact (sub_eq_iff_eq_add'.mpr ((integral_add_compl hd hf.integrable).trans hf.mass).symm)
  change 2*p * tv f (uniform D) = _
  rw [hz, he, projected_mass i k hf hp s hm, integral_div, mul_div_cancel₀ _ (by positivity)]
  have ht : IntegrableOn (Function.uncurry (sectionQ i k s f p)) E (volume.prod volume) :=
    (sectionQ_integrable i k s hf p).integrableOn
  rw [Measure.volume_eq_prod]
  exact setIntegral_prod _ ht

theorem sectionQ_inner_mass (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    (∫ u in core (1-r), marginal q u) = 4*r*(1-r) + capMass q r ∧
      capMass q r ≤ 2*r^2 := by
  let q := sectionQ i k s f p
  let r := radius p
  obtain ⟨hr,hr',hrp⟩ := radius_facts hp hp'
  obtain ⟨_,hmiss,hd⟩ := sectionQ_distance i k s hf ho hp hp' hk
  have ht := sectionQ_excess i k s hf ho hp hp' hk
  have hi := sectionQ_integrable i k s hf p
  have hm : Integrable (marginal q) := hi.integral_prod_left
  have h0 : IntegrableOn (fun _ : ℝ => 2*r) (core (1-r)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hq : IntegrableOn (fun u => marginal q u + missing q r u) (core (1-r)) :=
    hm.integrableOn.add hmiss
  have he : ∀ᵐ u, excess q r u = marginal q u + missing q r u - 2*r := by
    filter_upwards [hi.prod_right_ae] with u hu
    change Integrable (q u) at hu
    have hm' := integral_add_compl (show MeasurableSet (core r) from measurableSet_Icc) hu
    unfold excess marginal missing core
    rw [integral_sub (integrableOn_const isCompact_Icc.measure_lt_top.ne) hu.integrableOn,
      setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_Icc_of_le (by dsimp [r]; linarith)]
    unfold core at hm'
    linarith
  have hm' : (∫ u in core (1-r), marginal q u) = 4*r*(1-r) + capMass q r := by
    have h := ht.symm.trans hd
    change (∫ u in core (1-r), excess q r u) = capMass q r +
      ∫ u in core (1-r), missing q r u at h
    rw [integral_congr_ae (ae_restrict_of_ae he), integral_sub hq h0,
      integral_add hm.integrableOn hmiss, setIntegral_const, smul_eq_mul,
      show volume.real (core (1-r)) = 2*(1-r) by
        rw [core, Real.volume_real_Icc_of_le (by dsimp [r]; linarith)]; ring] at h
    linarith
  have hu : (∫ u in core (1-r), marginal q u) ≤ 2*p := by
    refine (setIntegral_le_integral hm ?_).trans_eq (sectionQ_mass i k s hf p)
    exact ae_of_all _ fun u => integral_nonneg (sectionQ_nonneg i k s hf hp u)
  refine ⟨hm',?_⟩
  change capMass q r ≤ 2*r^2
  have : 2*r-r^2 = p := hrp
  nlinarith only [this, hu, hm']


private lemma sq_int {g : ℝ → ℝ} {a : ℝ} (hg : IntegrableOn g (core a))
    (hb : ∀ x, |g x| ≤ 4) : IntegrableOn (fun x => g x ^ 2) (core a) := by
  simp_rw [sq]
  exact Integrable.mul_bdd (c := 4) hg hg.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)

/-- The two square integrability fields of SectionEstimates require only
boundedness, support and Fubini. -/
theorem sectionQ_squares (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    IntegrableOn (fun u => (excess q r u + missing q r u)^2) (core (1-r)) ∧
    IntegrableOn (fun u => (marginal q u - 2*r)^2) (core (1-r)) := by
  let q := sectionQ i k s f p
  let r := radius p
  obtain ⟨hr,hr',_⟩ := radius_facts hp hp'
  have hq := sectionQ_integrable i k s hf p
  have hm : Integrable (marginal q) := hq.integral_prod_left
  have ht : IntegrableOn (missing q r) (core (1-r)) :=
    (sectionQ_distance i k s hf ho hp hp' hk).2.1
  have hd : Integrable (Function.uncurry q)
      ((volume.restrict (core (1-r))).prod (volume.restrict (core r)ᶜ)) := by
    rw [Measure.prod_restrict]
    exact hq.integrableOn
  have he : IntegrableOn (excess q r) (core (1-r)) := hd.integral_prod_left
  have hnon (u w) : 0 ≤ q u w := sectionQ_nonneg i k s hf hp u w
  have hone (u w) : q u w ≤ 1 := sectionQ_le_one i k s hf ho hp hk u w
  have hbound : Integrable ((core 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hdom (u w : ℝ) : q u w ≤ (core 1).indicator (fun _ => (1:ℝ)) w := by
    by_cases hw : w ∈ core 1
    · rw [indicator_of_mem hw]; exact hone u w
    · have hw' : 1 < |w| := lt_of_not_ge fun h => hw (abs_le.mp h)
      rw [indicator_of_notMem hw]
      exact (sectionQ_support i k s ho p u w (by linarith [abs_nonneg u])).le
  have hb (u : ℝ) : marginal q u ≤ 2 := by
    apply (integral_mono_of_nonneg (ae_of_all _ (hnon u)) hbound (ae_of_all _ (hdom u))).trans
    rw [integral_indicator_const _ (show MeasurableSet (core 1) from measurableSet_Icc),
      smul_eq_mul, core, Real.volume_real_Icc]; norm_num
  constructor
  · apply sq_int (he.add ht)
    intro u
    have h₁ : 0 ≤ excess q r u := integral_nonneg (hnon u)
    have h₂ : 0 ≤ missing q r u := integral_nonneg fun w => sub_nonneg.mpr (hone u w)
    have h₃ : excess q r u ≤ 2 := by
      have hi : Integrable (q u) := by
        have hmeas : Measurable (q u) :=
          (sectionQ_measurable i k s hf p).comp (measurable_const.prodMk measurable_id)
        apply hbound.mono' hmeas.aestronglyMeasurable
        refine ae_of_all _ fun w => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hnon u w)]
        exact hdom u w
      exact (setIntegral_le_integral hi (ae_of_all _ (hnon u))).trans (hb u)
    have h₄ : missing q r u ≤ 2 := by
      have hi : IntegrableOn (fun _ => (1:ℝ)) (core r) :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      apply (integral_mono_of_nonneg (ae_of_all _ (fun w => sub_nonneg.mpr (hone u w))) hi
        (ae_of_all _ fun w => sub_le_self _ (hnon u w))).trans
      rw [setIntegral_const, smul_eq_mul, core, Real.volume_real_Icc_of_le
        (by dsimp [r]; linarith)]
      dsimp [r]
      linarith
    rw [Pi.add_apply, abs_of_nonneg (add_nonneg h₁ h₂)]
    linarith
  · apply sq_int (hm.integrableOn.sub
      (integrableOn_const isCompact_Icc.measure_lt_top.ne))
    intro u
    have hm0 : 0 ≤ marginal q u := integral_nonneg (hnon u)
    rw [abs_le]
    dsimp [r]
    constructor <;> linarith [hb u]

end StripProof
end Diagonal
