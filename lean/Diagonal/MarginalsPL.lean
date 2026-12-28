-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MarginalsBase
public import Diagonal.ShellsProjection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals
open OneDim.Projection Match.Shells Real
variable {n k : ℕ} {f g h : Density n}

/-! Prékopa on unbounded domains by truncating all three sections
to the same closed ball for the sup norm. -/

def LC {X : Type*} [AddCommMonoid X] [Module ℝ X] (p : X → ℝ) : Prop :=
  ConcaveOn ℝ {x | 0 < p x} (fun x => log (p x))

theorem pos_indicator {s : Set (V n)} {x : V n} :
    0 < s.indicator f x ↔ x ∈ s ∧ 0 < f x := by
  by_cases hx : x ∈ s <;> simp [hx]

theorem cut_chord {s : Set (V n)} (hs : Convex ℝ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hc : Chord f g h a b) :
    Chord (s.indicator f) (s.indicator g) (s.indicator h) a b := by
  intro x y hx hy
  obtain ⟨hx',hx⟩ := pos_indicator.mp hx
  obtain ⟨hy',hy⟩ := pos_indicator.mp hy
  rw [indicator_of_mem hx',indicator_of_mem hy',indicator_of_mem (hs hx' hy' ha hb hab)]
  exact hc _ _ hx hy

theorem cut_lc {s : Set (V n)} (hs : Convex ℝ s) (hf : LC f) : LC (s.indicator f) := by
  have h {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Chord (s.indicator f) (s.indicator f) (s.indicator f) a b :=
    cut_chord hs ha hb hab fun _ _ hx hy => ⟨hf.1 hx hy ha hb hab, hf.2 hx hy ha hb hab⟩
  exact ⟨fun _ hx _ hy _ _ ha hb hab => (h ha hb hab _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hab => (h ha hb hab _ _ hx hy).2⟩

structure Section (f : Density n) : Prop where
  nn : ∀ x, 0 ≤ f x
  int : Integrable f
  meas : Measurable f
  bound : ∃ C, ∀ x, f x ≤ C
  lc : LC f

def cut (f : Density n) (R : ℝ) := (Metric.closedBall (0 : V n) R).indicator f

theorem Section.bounded (hf : Section f) {R : ℝ} (hR : 0 < R) : Bounded R (cut f R) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hR,indicator_nonneg (fun _ _ => hf.nn _), fun x hx j => ?_,
    hf.meas.indicator measurableSet_closedBall, ⟨C, fun x => ?_⟩,
    cut_lc (convex_closedBall _ _) hf.lc⟩
  · have h : ‖x‖ ≤ R := by simpa using (pos_indicator.mp hx).1
    exact (norm_le_pi_norm x j).trans h
  unfold cut
  by_cases hx : x ∈ Metric.closedBall (0 : V n) R
  · rw [indicator_of_mem hx]; exact hC x
  rw [indicator_of_notMem hx]
  exact (hf.nn _).trans (hC x)

theorem Section.limit (hf : Section f) :
    Tendsto (fun R => ∫ x, cut f R x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence f
    (.of_forall fun _ => (hf.meas.indicator measurableSet_closedBall).aestronglyMeasurable)
    (.of_forall fun R => .of_forall fun x => ?_) hf.int (.of_forall fun x => ?_)
  · unfold cut
    by_cases hx : x ∈ Metric.closedBall (0 : V n) R
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (hf.nn x)]
    rw [indicator_of_notMem hx,norm_zero]
    exact hf.nn x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ‖x‖] with R hR
  exact (indicator_of_mem (show x ∈ Metric.closedBall (0 : V n) R by simpa using hR) f).symm

theorem pl (hf : Section f) (hg : Section g) (hh : Section h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hc : Chord f g h a b)
    (hp : 0 < ∫ x, f x) (hq : 0 < ∫ x, g x) :
    exp (a * log (∫ x, f x) + b * log (∫ x, g x)) ≤ ∫ x, h x := by
  refine le_of_tendsto_of_tendsto ((continuous_exp.tendsto _).comp
    (((hf.limit.log hp.ne').const_mul a).add ((hg.limit.log hq.ne').const_mul b))) hh.limit ?_
  filter_upwards [eventually_gt_atTop 0, hf.limit.eventually_const_lt hp,
    hg.limit.eventually_const_lt hq] with R hR hp' hq'
  obtain ⟨hr,hl⟩ := bounded_pl (hf.bounded hR) (hg.bounded hR) (hh.bounded hR)
    ha hb hab (cut_chord (convex_closedBall _ _) ha hb hab hc) hp' hq'
  exact (exp_le_exp.mpr hl).trans_eq (exp_log hr)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X × V k → V n}

structure Chart (T : X × V k → V n) : Prop where
  cont : Continuous T
  dom : ∀ x z, ‖z‖ ≤ ‖T (x,z)‖
  lin : ∀ p q (a b : ℝ), T (a • p + b • q) = a • T p + b • T q

theorem Chart.chord (ht : Chart T) (hf : IsLaw f) (u v : X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Chord (fun z => f (T (u,z))) (fun z => f (T (v,z)))
      (fun z => f (T (a • u + b • v,z))) a b := by
  intro x y hx hy
  have he : T (a • u + b • v, a • x + b • y) = a • T (u,x) + b • T (v,y) :=
    ht.lin (u,x) (v,y) a b
  dsimp only
  rw [he]
  exact ⟨hf.concave.1 hx hy ha hb hab,hf.concave.2 hx hy ha hb hab⟩

theorem Chart.sectionAt (ht : Chart T) (hf : IsLaw f) (u : X) :
    Section (fun z => f (T (u,z))) := by
  obtain ⟨z,_,hm⟩ := hf.asLogLaw.mode
  have h {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Chord (fun z => f (T (u,z))) (fun z => f (T (u,z))) (fun z => f (T (u,z))) a b := by
    simpa only [← add_smul,hab,one_smul] using ht.chord hf u u ha hb hab
  refine ⟨fun _ => hf.nonneg _,fiber_int hf ht.cont ht.dom u,
    (hf.upper.comp (ht.cont.comp (continuous_const.prodMk continuous_id))).measurable,
    ⟨f z,fun _ => hm _⟩,?_,?_⟩
  · exact fun _ hx _ hy _ _ ha hb hab => (h ha hb hab _ _ hx hy).1
  exact fun _ hx _ hy _ _ ha hb hab => (h ha hb hab _ _ hx hy).2

theorem Chart.lc (ht : Chart T) (hf : IsLaw f) : LC (profile f T) := by
  have h {u v : X} {a b : ℝ} (hu : 0 < profile f T u) (hv : 0 < profile f T v)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      exp (a * log (profile f T u) + b * log (profile f T v)) ≤ profile f T (a • u + b • v) :=
    pl (ht.sectionAt hf u) (ht.sectionAt hf v) (ht.sectionAt hf _) ha hb hab
      (ht.chord hf u v ha hb hab) hu hv
  refine ⟨fun _ hx _ hy _ _ ha hb hab => (exp_pos _).trans_le (h hx hy ha hb hab),?_⟩
  intro x hx y hy a b ha hb hab
  simpa only [log_exp,smul_eq_mul] using log_le_log (exp_pos _) (h hx hy ha hb hab)

end Diagonal.Marginals
