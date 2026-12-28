-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiamondMomentsBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.StripProof
open PeakProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

namespace DiamondMoments

lemma along_int (hf : IsLaw f) (ho : OnCube f) (p : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun u => g u * marginal (sectionQ i k s f p) u) := by
  have hq : Integrable (marginal (sectionQ i k s f p)) :=
    (sectionQ_integrable i k s hf p).integral_prod_left
  have hi := IntegrableOn.continuousOn_mul hg.continuousOn hq.integrableOn
    (show IsCompact (core 1) from isCompact_Icc)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro u hu
  have hu' : 1 < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
  have he (w : ℝ) := sectionQ_support i k s ho p u w (by linarith [abs_nonneg w])
  simp [marginal, he]

lemma along_second (hf : IsLaw f) (ho : OnCube f) (p : ℝ) :
    (∫ u, u ^ 2 * marginal (sectionQ i k s f p) u) =
    2*p * (transverse f i (i.succAbove k) (!s) + avgMean f i (i.succAbove k) s ^ 2) := by
  have h := sectionQ_second i k hf ho p s (!s)
  cases s <;> simpa [marginal, transverse, avgMean, pairCoord, orient,
    sub_eq_add_neg, integral_const_mul] using h

lemma gap_along (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    let q := sectionQ i k s f p
    let r := radius p
    (∫ u in core (1-r), g u * marginal (modelQ r) u) -
      (∫ u in core (1-r), g u * marginal q u) +
      (∫ u in (core (1-r))ᶜ, g u * gap q r u) =
    (∫ u, g u * marginal (modelQ r) u) - (∫ u, g u * marginal q u) := by
  have hi := along_int i k s (strip_body hp hp' i (i.succAbove k) s).isLaw
    (model_onCube i k s p) p hg
  rw [model_eq i k s hp hp'] at hi
  have hq := along_int i k s hf ho p hg
  have h := integral_add_compl (show MeasurableSet (core (1-radius p)) from measurableSet_Icc)
    (gap_weight i k s hf ho hp hp' hg)
  simp only [gap, mul_sub] at h ⊢
  rw [integral_sub hi.integrableOn hq.integrableOn, integral_sub hi hq] at h
  exact h

lemma model_first_inner {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ u in core (1-r), u * marginal (modelQ r) u) = 0 := by
  have he : ∀ u ∈ core (1-r), u * marginal (modelQ r) u = u * (2*r) :=
    fun _ hu => by rw [model_marginal hr hu]
  rw [setIntegral_congr_fun (show MeasurableSet (core (1-r)) from measurableSet_Icc) he,
    integral_mul_const, core, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(1-r) ≤ 1-r),
    integral_id]
  ring

lemma model_second_inner {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ u in core (1-r), u ^ 2 * marginal (modelQ r) u) =
      4*r*(1-r) * (1-r)^2 / 3 := by
  have he : ∀ u ∈ core (1-r), u^2 * marginal (modelQ r) u = u^2 * (2*r) :=
    fun _ hu => by rw [model_marginal hr hu]
  rw [setIntegral_congr_fun (show MeasurableSet (core (1-r)) from measurableSet_Icc) he,
    integral_mul_const, core, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(1-r) ≤ 1-r),
    integral_pow]
  norm_num
  ring

lemma cap_first (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    |∫ u in (core (1-r))ᶜ, u * gap q r u| ≤ capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  have hi := gap_int i k s hf hp hp'
  have hj := gap_weight i k s hf ho hp hp' (g := fun u => u) continuous_id
  change |∫ u in (core (1-r))ᶜ, u * gap q r u| ≤ capMass q r
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← gap_mass i k s hf ho hp hp' hk]
  refine setIntegral_mono_on hj.abs.integrableOn hi.integrableOn measurableSet_Icc.compl ?_
  intro u hu
  by_cases hx : u ∈ core 1
  · have h := gap_cap i k s hf ho hp hk hu
    rw [abs_mul, abs_of_nonneg h]
    exact mul_le_of_le_one_left h (abs_le.mpr hx)
  · rw [gap_off i k s ho hx, mul_zero, abs_zero]

lemma cap_second (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    (1-r)^2 * capMass q r ≤ ∫ u in (core (1-r))ᶜ, u^2 * gap q r u := by
  let q := sectionQ i k s f p
  let r := radius p
  have hi := gap_int i k s hf hp hp'
  have hj := gap_weight i k s hf ho hp hp' (g := fun u => u^2) (by fun_prop)
  change (1-r)^2 * capMass q r ≤ ∫ u in (core (1-r))ᶜ, u^2 * gap q r u
  rw [← gap_mass i k s hf ho hp hp' hk, ← integral_const_mul]
  refine setIntegral_mono_on (hi.const_mul _).integrableOn hj.integrableOn
    measurableSet_Icc.compl ?_
  intro u hu
  have hx : 1-r < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
  have hb : 0 ≤ 1-r := sub_nonneg.mpr (radius_facts hp hp').2.1.le
  have hs := pow_le_pow_left₀ hb hx.le 2
  rw [sq_abs] at hs
  exact mul_le_mul_of_nonneg_right hs (gap_cap i k s hf ho hp hk hu)

lemma inner_pos (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) (hk : Peak f p) :
    0 < innerMass (sectionQ i k s f p) (radius p) := by
  obtain ⟨hr,hr',_⟩ := radius_facts hp hp'
  have hb := sub_pos.mpr hr'
  rw [innerMass, (sectionQ_inner_mass i k s hf ho hp hp' hk).1]
  exact add_pos_of_pos_of_nonneg (by positivity) (cap_nonnegative i k s hf ho hp hk _)

end DiamondMoments

open DiamondMoments

/-- The signed error in the interior first moment is precisely the first
moment of the missing mass on the caps. -/
theorem sectionQ_first_eq (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    innerMass q r * (1-r) * innerMean q r - 2*p*avgMean f i (i.succAbove k) s =
      ∫ u in (core (1-r))ᶜ, u * gap q r u := by
  let q := sectionQ i k s f p
  let r := radius p
  obtain ⟨hr,hr',_⟩ := radius_facts hp hp'
  have hm : 0 < innerMass q r := inner_pos i k s hf ho hp hp' hk
  have hb : 0 < 1-r := sub_pos.mpr hr'
  have hmodel : (∫ u, u * marginal (modelQ r) u) = 0 := by
    rw [← model_eq i k s hp hp']
    unfold marginal
    rw [sectionQ_avg i k (strip_body hp hp' _ _ _).isLaw (model_onCube i k s p) p s,
      model_center i k s hp hp']
    simp
  have hq : (∫ u, u * marginal q u) = 2*p*avgMean f i (i.succAbove k) s :=
    sectionQ_avg i k hf ho p s
  have h := gap_along i k s hf ho hp hp' (g := fun u => u) continuous_id
  dsimp only at h ⊢
  rw [model_first_inner hr.le hr'.le, hmodel, hq] at h
  have he : innerMass q r * (1-r) * innerMean q r =
      ∫ u in core (1-r), u * marginal q u := by
    rw [innerMean, mul_comm (innerMass q r), mul_div_cancel₀ _ (by positivity)]
  rw [he]
  linarith only [h]

theorem sectionQ_first (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    |innerMass q r * (1-r) * innerMean q r - 2*p*avgMean f i (i.succAbove k) s| ≤
      capMass q r := by
  dsimp only
  rw [sectionQ_first_eq i k s hf ho hp hp' hk]
  exact cap_first i k s hf ho hp hp' hk

/-- The second moment loss includes the full cap contribution at cost
at least (1-r)^2 per unit of missing mass. -/
theorem sectionQ_second_loss (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    innerMass q r * (1-r)^2 * innerDeficit q r / 3 +
      (2*(1-r)^2 / 3) * capMass q r - innerMass q r * (1-r)^2 * innerMean q r ^ 2 +
      2*p*avgMean f i (i.succAbove k) s ^ 2 ≤ loss f p i (i.succAbove k) s := by
  let q := sectionQ i k s f p
  let r := radius p
  obtain ⟨hr,hr',_⟩ := radius_facts hp hp'
  have hm : 0 < innerMass q r := inner_pos i k s hf ho hp hp' hk
  have hb : 0 < 1-r := sub_pos.mpr hr'
  have hmodel : (∫ u, u^2 * marginal (modelQ r) u) =
      2*p * transverse (uniform (strip p i (i.succAbove k) s)) i (i.succAbove k) (!s) := by
    rw [← model_eq i k s hp hp', along_second i k s (strip_body hp hp' _ _ _).isLaw
      (model_onCube i k s p) p, avgMean, model_center i k s hp hp']
    simp
  have h := gap_along i k s hf ho hp hp' (g := fun u => u^2) (by fun_prop)
  dsimp only at h ⊢
  rw [model_second_inner hr.le hr'.le, hmodel, along_second i k s hf ho p] at h
  have he : innerMass q r * (1-r)^2 * innerDeficit q r / 3 -
      innerMass q r * (1-r)^2 * innerMean q r ^ 2 =
      innerMass q r * (1-r)^2 / 3 - (∫ u in core (1-r), u^2 * marginal q u) := by
    rw [innerDeficit]
    field_simp
    ring
  have hm' : innerMass q r = 4*r*(1-r) + capMass q r :=
    (sectionQ_inner_mass i k s hf ho hp hp' hk).1
  have hmass := congrArg (fun m => m * (1-r)^2) hm'
  have hc := cap_second i k s hf ho hp hp' hk
  dsimp only [q,r] at he hmass hc
  rw [loss]
  linarith only [h,he,hmass,hc]

end Diagonal.StripProof
