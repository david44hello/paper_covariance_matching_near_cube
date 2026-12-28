-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiamondMomentsAlong
public import Diagonal.DiamondMomentsDepth
public import Diagonal.DiamondMomentsShift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.StripProof
open PeakProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

namespace DiamondMoments

lemma edge_bound {r w t : ℝ} (hw : |w| ≤ r) (ht : t ≤ 1) :
    (w^2-r^2)*t - (w^2-r^2)*1 ≤ 2*r*((r-|w|)*(1-t)) := by
  have he : w^2-r^2 = -(r+|w|)*(r-|w|) := by nlinarith [sq_abs w]
  calc
    _ = (r+|w|)*((r-|w|)*(1-t)) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht))

/-- In the inner interval the model fills the strip. The part of the
shifted moment inside the strip is bounded by twice r times the depth. -/
lemma shifted_inner (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) (hk : Peak f p)
    {u : ℝ} (hu : u ∈ core (1-radius p)) :
    let q := sectionQ i k s f p
    let r := radius p
    shifted q r u - shifted (modelQ r) r u ≤
      (∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w) + 2*r*capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  let G := fun w => (w^2-r^2)*q u w - (w^2-r^2)*modelQ r u w
  have hr : 0 < r := (radius_facts hp hp').1
  have hm : MeasurableSet (core r) := measurableSet_Icc
  have hq := shifted_fiber i k s hf ho hp hk r u
  have hs := shifted_model_fiber r u
  have hi : Integrable G := hq.sub' hs
  have he : shifted q r u - shifted (modelQ r) r u = ∫ w, G w := by
    rw [shifted, shifted, ← integral_sub hq hs]
  have hext : (∫ w in (core r)ᶜ, G w) = ∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w := by
    have hset : {w : ℝ | r < |w|} = (core r)ᶜ := by
      ext w
      simp only [core, mem_compl_iff, mem_Icc, ← abs_le, not_le, mem_ofPred_eq]
    rw [hset]
    refine setIntegral_congr_fun hm.compl fun w hw => ?_
    have hw' : w ∉ core r := hw
    have hu' : u ∈ core (1-r) := hu
    unfold G
    rw [model_inner hu', indicator_of_notMem hw', mul_zero, sub_zero]
  have hinner : (∫ w in core r, G w) ≤ 2*r*capMass q r := by
    have hd : (∫ w in core r, (r-|w|)*(1-q u w)) ≤ capMass q r :=
      sectionQ_depth_integral i k s hf ho hp hp' hk (abs_le.mpr hu)
    have ht := depth_int i k s hf ho hp hk r u
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*r))
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi.integrableOn (ht.const_mul _) hm fun w hw => ?_
    have hu' : u ∈ core (1-r) := hu
    unfold G
    rw [model_inner hu', indicator_of_mem hw]
    exact edge_bound (abs_le.mpr hw) (sectionQ_le_one i k s hf ho hp hk u w)
  change shifted q r u - shifted (modelQ r) r u ≤
    (∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w) + 2*r*capMass q r
  rw [he, ← integral_add_compl hm hi, hext, add_comm]
  exact add_le_add_right hinner _

lemma shifted_inner_total (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    (∫ u in core (1-r), shifted q r u - shifted (modelQ r) r u) ≤
      (∫ u in core (1-r), ∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w) + 4*r*capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  let E := fun u => ∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w
  have hr : 0 < r := (radius_facts hp hp').1
  have hr' : r < 1 := (radius_facts hp hp').2.1
  have hd : 0 ≤ capMass q r := cap_nonnegative i k s hf ho hp hk r
  have hi : IntegrableOn E (core (1-r)) := sectionQ_exterior_int i k s hf ho p
  have hc : IntegrableOn (fun _ : ℝ => 2*r*capMass q r) (core (1-r)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hh : IntegrableOn (fun u => E u + 2*r*capMass q r) (core (1-r)) := hi.add hc
  have hj : Integrable (fun u => shifted q r u - shifted (modelQ r) r u) :=
    shifted_gap_int i k s hf ho hp hp'
  have h := setIntegral_mono_on hj.integrableOn hh measurableSet_Icc
    (fun _ hu => shifted_inner i k s hf ho hp hp' hk hu)
  rw [integral_add hi hc, setIntegral_const, smul_eq_mul, core_length (sub_nonneg.mpr hr'.le)] at h
  refine h.trans (add_le_add_right ?_ _)
  have hmul := mul_le_mul_of_nonneg_right (show 2*(1-r) ≤ 2 by linarith)
    (show 0 ≤ 2*r*capMass q r by positivity)
  linarith only [hmul]

lemma shifted_cap_total (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    (∫ u in (core (1-r))ᶜ, shifted q r u - shifted (modelQ r) r u) ≤ r^2*capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  have hj : Integrable (fun u => shifted q r u - shifted (modelQ r) r u) :=
    shifted_gap_int i k s hf ho hp hp'
  dsimp only
  rw [← gap_mass i k s hf ho hp hp' hk, ← integral_const_mul]
  exact setIntegral_mono_on hj.integrableOn ((gap_int i k s hf hp hp').const_mul _).integrableOn
    measurableSet_Icc.compl fun _ hu => shifted_cap i k s hf ho hp hk hu

end DiamondMoments

open DiamondMoments

/-- §9 change of mass for the transverse gain. The exterior integral is
left in the form used by the one-dimensional secant estimate. -/
theorem sectionQ_gain (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    gain f p i (i.succAbove k) s ≤
      (∫ u in core (1-r), ∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w) +
        (4*r+r^2)*capMass q r := by
  have hi := shifted_inner_total i k s hf ho hp hp' hk
  have hc := shifted_cap_total i k s hf ho hp hp' hk
  have he := gain_identity i k s hf ho hp hp'
  have hj := shifted_gap_int i k s hf ho hp hp'
  have hn : 0 ≤ 2*p*pairCoord i (i.succAbove k) s (mean f)^2 := by positivity
  dsimp only at hi hc he hj ⊢
  rw [← integral_add_compl (show MeasurableSet (core (1-radius p)) from measurableSet_Icc) hj] at he
  linarith only [hi,hc,he,hn]

end Diagonal.StripProof
