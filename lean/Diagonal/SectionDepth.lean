-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Depth
public import Diagonal.Spill
public import Diagonal.Interior

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof

/-- Unnormalized section mass on the diamond |u|+|w| ≤ 1. -/
structure SectionLaw (q : ℝ → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  nonneg : ∀ u w, 0 ≤ q u w
  le_one : ∀ u w, q u w ≤ 1
  support : ∀ u w, 1 < |u| + |w| → q u w = 0
  log_concave : ∀ w, ConcaveOn ℝ {u | 0 < q u w} (fun u => Real.log (q u w))

def core (b : ℝ) := Icc (-b) b
def missing (q : ℝ → ℝ → ℝ) (r u : ℝ) :=
  ∫ w in core r, (1 - q u w)
def excess (q : ℝ → ℝ → ℝ) (r u : ℝ) :=
  ∫ w in (core r)ᶜ, q u w
def marginal (q : ℝ → ℝ → ℝ) (u : ℝ) := ∫ w, q u w

def capLine (q : ℝ → ℝ → ℝ) (r w : ℝ) :=
  (∫ v in Icc (-(1 - |w|)) (-(1-r)), (1 - q v w)) +
  (∫ v in Icc (1-r) (1 - |w|), (1 - q v w))

def capMass (q : ℝ → ℝ → ℝ) (r : ℝ) :=
  ∫ w in core r, capLine q r w

variable {q : ℝ → ℝ → ℝ} {r b p : ℝ}

theorem section_int {g : ℝ → ℝ} (hg : Measurable g) (hl : ∀ t, 0 ≤ g t)
    (hu : ∀ t, g t ≤ 1) (a b : ℝ) : IntegrableOn g (Icc a b) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc a b) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact hi.mono' hg.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hl t)] using hu t)

theorem SectionLaw.along (h : SectionLaw q) (w a b : ℝ) :
    IntegrableOn (fun u => q u w) (Icc a b) :=
  section_int (h.measurable.comp (measurable_id.prodMk measurable_const))
    (fun u => h.nonneg u w) (fun u => h.le_one u w) a b

theorem SectionLaw.across (h : SectionLaw q) (u a b : ℝ) :
    IntegrableOn (q u) (Icc a b) :=
  section_int (h.measurable.comp (measurable_const.prodMk measurable_id))
    (h.nonneg u) (h.le_one u) a b

theorem SectionLaw.line_bound (hq : SectionLaw q) (hr : r ≤ 1)
    {u : ℝ} (hu : |u| ≤ 1-r) {w : ℝ} (hw : |w| ≤ r) :
    (r - |w|) * (1 - q u w) ≤ capLine q r w := by
  rcases hw.eq_or_lt with he | he
  · rw [he, sub_self, zero_mul]
    exact add_nonneg (integral_nonneg fun x => sub_nonneg.mpr (hq.le_one x w))
      (integral_nonneg fun x => sub_nonneg.mpr (hq.le_one x w))
  · have h := cap_interpolation (q := fun v => q v w) (sub_pos.mpr he)
      (sub_nonneg.mpr hr) hu (hq.along w _ _) (fun x _ => hq.le_one x w)
      (fun _ _ hx hy => chord_min (fun t => hq.nonneg t w) (hq.log_concave w) hx hy)
    rw [show 1-r + (r - |w|) = 1 - |w| by ring] at h
    exact h

theorem SectionLaw.depth (hq : SectionLaw q) (hr : r ≤ 1)
    (hi : IntegrableOn (capLine q r) (core r)) {u : ℝ} (hu : |u| ≤ 1-r) :
    missing q r u ^ 2 ≤ 8 * capMass q r := by
  have hg : IntegrableOn (fun w => 1 - q u w) (core r) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).sub (hq.across u _ _)
  have hn (x : ℝ) : 0 ≤ 1 - q u x := sub_nonneg.mpr (hq.le_one _ _)
  have h := strip_depth r _ hg (fun x _ => hn x) (fun x _ => sub_le_self _ (hq.nonneg _ _))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hm : IntegrableOn (fun w => (r - |w|) * (1 - q u w)) (core r) := by
    refine hi.mono' ((continuous_const.sub continuous_id.abs).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (core r) from measurableSet_Icc)] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mpr hw)) (hn w))]
    exact hq.line_bound hr hu (abs_le.mpr hw)
  exact setIntegral_mono_on hm hi measurableSet_Icc
    (fun _ hw => hq.line_bound hr hu (abs_le.mpr hw))

theorem SectionLaw.fiber_int (hq : SectionLaw q) (u : ℝ) : Integrable (q u) := by
  have hi := (integrable_indicator_iff measurableSet_Icc).mpr (hq.across u (-1) 1)
  refine hi.congr (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ Icc (-1:ℝ) 1
  · exact indicator_of_mem hw _
  · rw [indicator_of_notMem hw]
    have ht : 1 < |w| := lt_of_not_ge (fun h => hw (abs_le.mp h))
    exact (hq.support u w (by linarith [abs_nonneg u])).symm

theorem SectionLaw.excess_eq (hq : SectionLaw q) (hr : 0 ≤ r) (u : ℝ) :
    excess q r u - missing q r u = marginal q u - 2*r := by
  have h := hq.fiber_int u
  have he := integral_add_compl (show MeasurableSet (core r) from measurableSet_Icc) h
  unfold excess missing marginal core at *
  rw [integral_sub (integrableOn_const isCompact_Icc.measure_lt_top.ne) h.integrableOn,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  linarith only [he]

end PeakProof
end Diagonal
