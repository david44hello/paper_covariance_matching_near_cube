-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripMoments
public import Diagonal.SectionDepth
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
open PeakProof

private lemma split_interval (f : ℝ → ℝ) (h : ∀ a b, IntegrableOn f (Icc a b))
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ x in Icc a c, f x) = (∫ x in Icc a b, f x) + ∫ x in Icc b c, f x := by
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (hab.trans hbc)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h _ _))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr (h _ _))).symm

def region (r : ℝ) := {y : ℝ × ℝ | |y.1|+|y.2| ≤ 1 ∧ |y.2| ≤ r}

variable {q : ℝ → ℝ → ℝ} {r : ℝ}

lemma rect_int (hi : Integrable (Function.uncurry q) (volume.prod volume)) (a b : ℝ) :
    Integrable (fun y : ℝ × ℝ => 1 - q y.1 y.2)
      ((volume.restrict (core a)).prod (volume.restrict (core b))) := by
  rw [Measure.prod_restrict]
  exact (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).sub
    hi.integrableOn

/-- Slice the model diamond at fixed w, retaining both end caps. -/
theorem split_region (hr' : r < 1)
    (hi : Integrable (Function.uncurry q) (volume.prod volume))
    (hline : ∀ w a b, IntegrableOn (fun u => q u w) (Icc a b)) :
    IntegrableOn (capLine q r) (core r) ∧
    IntegrableOn (missing q r) (core (1-r)) ∧
    (∫ y in region r, 1 - q y.1 y.2) =
      capMass q r + ∫ u in core (1-r), missing q r u := by
  let D := {y : ℝ × ℝ | |y.1| + |y.2| ≤ 1}
  let F := fun y : ℝ × ℝ => 1 - q y.1 y.2
  have hm : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hd : region r = (core 1 ×ˢ core r) ∩ D := by
    ext y
    simp only [region, D, core, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, ← abs_le]
    have := abs_nonneg y.2
    grind
  let T := fun w => ∫ u in core 1, D.indicator F (u,w)
  let R := fun w => ∫ u in core (1-r), F (u,w)
  have hT : Integrable (D.indicator F)
      ((volume.restrict (core 1)).prod (volume.restrict (core r))) :=
    (rect_int hi 1 r).indicator hm
  have hR := rect_int hi (1-r) r
  have he : ∀ w ∈ core r, T w = capLine q r w + R w := by
    intro w hw
    have hle : |w| ≤ r := abs_le.mpr hw
    have hline' (a b : ℝ) : IntegrableOn (fun u => 1-q u w) (Icc a b) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).sub (hline w a b)
    let g := fun u => 1-q u w
    have hslice : (fun u => D.indicator F (u,w)) = (core (1-|w|)).indicator g := by
      ext u
      have h : (u,w) ∈ D ↔ u ∈ core (1-|w|) := by
        change |u|+|w| ≤ 1 ↔ _; rw [← le_sub_iff_add_le, abs_le, core, mem_Icc]
      by_cases hx : (u,w) ∈ D
      · rw [indicator_of_mem hx, indicator_of_mem (h.mp hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]
    have hs : core (1-|w|) ⊆ core 1 :=
      Icc_subset_Icc (by linarith [abs_nonneg w]) (by linarith [abs_nonneg w])
    unfold T
    rw [hslice, setIntegral_indicator (show MeasurableSet (core (1-|w|)) from measurableSet_Icc),
      inter_eq_self_of_subset_right hs, core,
      split_interval g hline' (b := -(1-r)) (by linarith) (by linarith),
      split_interval g hline' (a := -(1-r)) (b := 1-r) (by linarith) (by linarith)]
    unfold R capLine core
    dsimp [F,g]
    ring
  have hcap : IntegrableOn (capLine q r) (core r) := by
    have hti : IntegrableOn T (core r) := hT.integral_prod_right
    have hri : IntegrableOn R (core r) := hR.integral_prod_right
    apply (hti.sub hri).congr
    filter_upwards [ae_restrict_mem (show MeasurableSet (core r) from measurableSet_Icc)] with w hw
    exact sub_eq_iff_eq_add.mpr (he w hw)
  refine ⟨hcap, hR.integral_prod_left, ?_⟩
  change (∫ y in region r, F y) = _
  rw [hd, ← setIntegral_indicator hm, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hT]
  change (∫ w in core r, T w) = _
  rw [setIntegral_congr_fun (show MeasurableSet (core r) from measurableSet_Icc) he,
    integral_add hcap (show IntegrableOn R (core r) volume from hR.integral_prod_right)]
  exact congrArg (fun x => capMass q r + x)
    ((integral_prod_symm _ hR).symm.trans (integral_prod _ hR))

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool) {f : Density (n+2)} {p : ℝ}

/-- The cap and inner missing masses in the distance field of SectionEstimates. -/
theorem sectionQ_distance (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) :
    let q := sectionQ i k s f p
    let r := radius p
    IntegrableOn (capLine q r) (core r) ∧ IntegrableOn (missing q r) (core (1-r)) ∧
    2*p*tv f (uniform (strip p i (i.succAbove k) s)) =
      capMass q r + ∫ u in core (1-r), missing q r u := by
  obtain ⟨_,hr',_⟩ := radius_facts hp hp'
  rw [sectionQ_tv i k hf ho hp hp' hk s]
  apply split_region hr' (sectionQ_integrable i k s hf p)
  intro w
  exact section_int ((sectionQ_measurable i k s hf p).comp (measurable_id.prodMk measurable_const))
    (fun u => sectionQ_nonneg i k s hf hp u w)
    (fun u => sectionQ_le_one i k s hf ho hp hk u w)

end StripProof
end Diagonal
