-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Diamond
public import Diagonal.StripMass

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.StripProof
open PeakProof

namespace DiamondMoments

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p r : ℝ}

/-- The projected model, sliced at fixed average coordinate. -/
def modelQ (r u : ℝ) : ℝ → ℝ :=
  (core (min r (1-|u|))).indicator (fun _ => 1)

lemma model_eq (hp : 0 < p) (hp' : p < 1) :
    sectionQ i k s (uniform (strip p i (i.succAbove k) s)) p = modelQ (radius p) := by
  ext u w
  rw [sectionQ, diamondQ_model i k s hp hp']
  have h : ![u,w] ∈ diamondStrip p ↔ w ∈ core (min (radius p) (1-|u|)) := by
    change |u| + |w| ≤ 1 ∧ |w| ≤ radius p ↔ _
    rw [core, mem_Icc, ← abs_le, le_min_iff, le_sub_iff_add_le', and_comm]
  unfold modelQ
  by_cases hw : ![u,w] ∈ diamondStrip p
  · rw [indicator_of_mem hw, indicator_of_mem (h.mp hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.mpr hw)]

lemma model_inner {u : ℝ} (hu : u ∈ core (1-r)) :
    modelQ r u = (core r).indicator (fun _ => 1) := by
  have h : |u| ≤ 1-r := abs_le.mpr hu
  rw [modelQ, min_eq_left (by linarith)]

lemma model_marginal (hr : 0 ≤ r) {u : ℝ} (hu : u ∈ core (1-r)) :
    marginal (modelQ r) u = 2*r := by
  rw [marginal, model_inner hu,
    integral_indicator_const _ (show MeasurableSet (core r) from measurableSet_Icc),
    smul_eq_mul, core, Real.volume_real_Icc_of_le (by linarith)]
  ring

lemma model_onCube (p : ℝ) : OnCube (uniform (strip p i (i.succAbove k) s)) := by
  intro x hx
  rw [uniform, indicator_of_notMem (show x ∉ strip p i (i.succAbove k) s from fun h => hx h.1)]

lemma model_center (hp : 0 < p) (hp' : p < 1) :
    mean (uniform (strip p i (i.succAbove k) s)) = 0 := by
  apply symm_mean
  refine ⟨strip_body hp hp' _ _ _, fun x => ?_⟩
  have he : (if s then -x (i.succAbove k) else - -x (i.succAbove k)) =
      -(if s then x (i.succAbove k) else -x (i.succAbove k)) := by cases s <;> rfl
  simp only [strip, Q, mem_inter_iff, mem_ofPred_eq, Pi.neg_apply, he, ← neg_add, abs_neg]

include i k s in
lemma model_total (hp : 0 < p) (hp' : p < 1) :
    Integrable (marginal (modelQ (radius p))) ∧ (∫ u, marginal (modelQ (radius p)) u) = 2*p := by
  rw [← model_eq i k s hp hp']
  have h := (strip_body hp hp' i (i.succAbove k) s).isLaw
  exact ⟨(sectionQ_integrable i k s h p).integral_prod_left, sectionQ_mass i k s h p⟩

lemma model_fiber_int (r u : ℝ) : Integrable (modelQ r u) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

lemma fiber_int (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p) (u : ℝ) :
    Integrable (sectionQ i k s f p u) := by
  have h := section_int (g := sectionQ i k s f p u)
    ((sectionQ_measurable i k s hf p).comp (measurable_const.prodMk measurable_id))
    (sectionQ_nonneg i k s hf hp u) (sectionQ_le_one i k s hf ho hp hk u) (-1) 1
  apply h.integrable_of_forall_notMem_eq_zero
  intro w hw
  have hw' : 1 < |w| := lt_of_not_ge fun he => hw (abs_le.mp he)
  exact sectionQ_support i k s ho p u w (by linarith [abs_nonneg u])

lemma cap_nonnegative (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p) (r : ℝ) :
    0 ≤ capMass (sectionQ i k s f p) r := by
  have h := sectionQ_le_one i k s hf ho hp hk
  exact integral_nonneg fun w => add_nonneg
    (integral_nonneg fun v => sub_nonneg.mpr (h v w))
    (integral_nonneg fun v => sub_nonneg.mpr (h v w))

lemma cap_compare (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    {u : ℝ} (hu : u ∉ core (1-radius p)) (w : ℝ) :
    sectionQ i k s f p u w ≤ modelQ (radius p) u w := by
  have hu' : 1-radius p < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
  rw [modelQ, min_eq_right (by linarith)]
  by_cases hw : w ∈ core (1-|u|)
  · rw [indicator_of_mem hw]
    exact sectionQ_le_one i k s hf ho hp hk _ _
  have hw' : 1-|u| < |w| := lt_of_not_ge fun h => hw (abs_le.mp h)
  rw [indicator_of_notMem hw, sectionQ_support i k s ho p u w (by linarith)]

/-- Difference of the projected marginals, signed on the core and nonnegative
on its complement. -/
def gap (q : ℝ → ℝ → ℝ) (r u : ℝ) := marginal (modelQ r) u - marginal q u

lemma gap_cap (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    {u : ℝ} (hu : u ∉ core (1-radius p)) :
    0 ≤ gap (sectionQ i k s f p) (radius p) u :=
  sub_nonneg.mpr (integral_mono (fiber_int i k s hf ho hp hk u) (model_fiber_int _ _)
    (cap_compare i k s hf ho hp hk hu))

lemma gap_int (hf : IsLaw f) (hp : 0 < p) (hp' : p < 1) :
    Integrable (gap (sectionQ i k s f p) (radius p)) :=
  (model_total i k s hp hp').1.sub (sectionQ_integrable i k s hf p).integral_prod_left

lemma gap_off (ho : OnCube f) {u : ℝ} (hu : u ∉ core 1) :
    gap (sectionQ i k s f p) (radius p) u = 0 := by
  have hu' : 1 < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
  have hq (w : ℝ) := sectionQ_support i k s ho p u w (by linarith [abs_nonneg w])
  have hm (w : ℝ) : modelQ (radius p) u w = 0 := by
    apply indicator_of_notMem
    intro hw
    have hl : |w| ≤ min (radius p) (1-|u|) := abs_le.mpr hw
    linarith [(le_min_iff.mp hl).2, abs_nonneg w]
  simp [gap, marginal, hq, hm]

lemma gap_weight (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun u => g u * gap (sectionQ i k s f p) (radius p) u) := by
  have hi := IntegrableOn.continuousOn_mul hg.continuousOn
    (gap_int i k s hf hp hp').integrableOn (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  exact hi.integrable_of_forall_notMem_eq_zero fun u hu => by
    rw [gap_off i k s ho hu, mul_zero]

lemma core_length {b : ℝ} (hb : 0 ≤ b) : volume.real (core b) = 2*b := by
  rw [core, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Equal full masses identify the missing mass on the caps using only
the already computed inner mass. -/
lemma gap_mass (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    (∫ u in (core (1-r))ᶜ, gap q r u) = capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  obtain ⟨hr,hr',_⟩ := radius_facts hp hp'
  obtain ⟨hi,ht⟩ := model_total i k s hp hp'
  have hq : Integrable (marginal q) := (sectionQ_integrable i k s hf p).integral_prod_left
  have hm : (∫ u in core (1-r), marginal (modelQ r) u) = 4*r*(1-r) := by
    rw [setIntegral_congr_fun (show MeasurableSet (core (1-r)) from measurableSet_Icc)
      (g := fun _ => 2*r)
      (fun _ hu => model_marginal hr.le hu), setIntegral_const, smul_eq_mul,
      core_length (sub_nonneg.mpr hr'.le)]
    ring
  have h := integral_add_compl (show MeasurableSet (core (1-r)) from measurableSet_Icc)
    (gap_int i k s hf hp hp')
  change (∫ u in core (1-r), gap q r u) + (∫ u in (core (1-r))ᶜ, gap q r u) =
    ∫ u, gap q r u at h
  have hmass : (∫ u, marginal q u) = 2*p := sectionQ_mass i k s hf p
  have hinner : (∫ u in core (1-r), marginal q u) = 4*r*(1-r) + capMass q r :=
    (sectionQ_inner_mass i k s hf ho hp hp' hk).1
  unfold gap at h
  rw [integral_sub hi.integrableOn hq.integrableOn, integral_sub hi hq, hm, ht, hmass, hinner] at h
  change (∫ u in (core (1-r))ᶜ, gap q r u) = capMass q r
  unfold gap
  linarith only [h]

end DiamondMoments
end Diagonal.StripProof
