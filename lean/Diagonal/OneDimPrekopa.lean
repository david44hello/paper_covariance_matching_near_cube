-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimPL
public import Diagonal.AffinityScalar
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

/-! Tensorization of the interval inequality. Boundedness and cube support
ensure integrability of every section, even at support endpoints. -/

open Real Affinity

namespace Projection
variable {n : ℕ}

/-- A bounded, pointwise log-concave section before normalization. -/
structure BoxFunction (f : Density n) : Prop where
  nn : ∀ x, 0 ≤ f x
  off : OnCube f
  meas : Measurable f
  bound : ∃ C, ∀ x, f x ≤ C
  lc : ConcaveOn ℝ {x | 0 < f x} (fun x => log (f x))

lemma box_of_law {f : Density n} (hf : IsLaw f) (ho : OnCube f) : BoxFunction f := by
  refine ⟨hf.nonneg,ho,hf.upper.measurable,?_,hf.concave⟩
  obtain ⟨w,_,hw⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (Q n).Nonempty from ⟨0,fun j => by simp⟩)
    (Q_body n).1 (hf.upper.upperSemicontinuousOn _)
  refine ⟨f w,fun x => ?_⟩
  by_cases hx : x ∈ Q n
  · exact hw hx
  rw [ho x hx]
  exact hf.nonneg _

lemma BoxFunction.int {f : Density n} (hf : BoxFunction f) : Integrable f := by
  obtain ⟨C,hC⟩ := hf.bound
  have hI : IntegrableOn (fun _ : V n => C) (Q n) :=
    integrableOn_const (Q_body n).1.measure_lt_top.ne
  refine (hI.integrable_indicator (Q_body n).1.measurableSet).mono'
    hf.meas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hf.nn x)]
  by_cases hx : x ∈ Q n
  · rw [indicator_of_mem hx]
    exact hC x
  rw [indicator_of_notMem hx,hf.off _ hx]

lemma combo (i : Fin (n+1)) (t u : ℝ) (x y : V n) (a b : ℝ) :
    i.insertNth (a*t+b*u) (a • x + b • y) =
      a • i.insertNth t x + b • i.insertNth u y := by
  ext j
  revert j
  rw [i.forall_iff_succAbove]
  simp [smul_eq_mul]

def Chord (f g h : Density n) (a b : ℝ) : Prop :=
  ∀ x y, 0 < f x → 0 < g y →
    0 < h (a • x + b • y) ∧ a*log (f x)+b*log (g y) ≤ log (h (a • x + b • y))

lemma BoxFunction.chord {f : Density n} (hf : BoxFunction f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) : Chord f f f a b :=
  fun _ _ hx hy => ⟨hf.lc.1 hx hy ha hb hab,hf.lc.2 hx hy ha hb hab⟩

lemma Chord.sectionAt {f g h : Density (n+1)} {a b : ℝ} (hc : Chord f g h a b)
    (i : Fin (n+1)) (t u : ℝ) :
    Chord (sectionAt f i t) (sectionAt g i u) (sectionAt h i (a*t+b*u)) a b := by
  intro x y hx hy
  unfold Affinity.sectionAt
  rw [combo]
  exact hc _ _ hx hy

lemma BoxFunction.slice {f : Density (n+1)} (hf : BoxFunction f) (i : Fin (n+1)) (t : ℝ) :
    BoxFunction (sectionAt f i t) := by
  have hc : Continuous (fun y : V n => (i.insertNth t y : V (n+1))) := by
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨continuous_const, fun j => continuous_apply j⟩
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨fun _ => hf.nn _,?_,hf.meas.comp hc.measurable,⟨C,fun _ => hC _⟩,?_⟩
  · exact fun x hx => hf.off _ (fun h => hx (fun j => by simpa using h (i.succAbove j)))
  have h {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Chord (sectionAt f i t) (sectionAt f i t) (sectionAt f i t) a b := by
    simpa only [← add_mul,hab,one_mul] using (hf.chord ha hb hab).sectionAt i t t
  exact ⟨fun _ hx _ hy _ _ ha hb hab => (h ha hb hab _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hab => (h ha hb hab _ _ hx hy).2⟩

/-- Prékopa-Leindler for the dimension needed in the induction. -/
def PL (n : ℕ) : Prop :=
  ∀ {f g h : Density n}, BoxFunction f → BoxFunction g → BoxFunction h →
    0 < (∫ x, f x) → 0 < (∫ x, g x) →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b=1 → Chord f g h a b →
      exp (a*log (∫ x, f x)+b*log (∫ x, g x)) ≤ ∫ x, h x

lemma chord_marginal (ih : PL n)
    {f g h : Density (n+1)} (hf : BoxFunction f) (hg : BoxFunction g) (hh : BoxFunction h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hc : Chord f g h a b)
    (i : Fin (n+1)) (x y : ℝ) (hx : 0 < marginal f i x) (hy : 0 < marginal g i y) :
    0 < marginal h i (a*x+b*y) ∧
    a*log (marginal f i x)+b*log (marginal g i y) ≤ log (marginal h i (a*x+b*y)) := by
  have he : exp (a*log (marginal f i x)+b*log (marginal g i y)) ≤ marginal h i (a*x+b*y) :=
    ih (hf.slice i x) (hg.slice i y) (hh.slice i _) hx hy ha hb hab (hc.sectionAt i x y)
  exact ⟨(exp_pos _).trans_le he, by simpa using log_le_log (exp_pos _) he⟩

lemma project (ih : PL n) {f : Density (n+1)} (hf : BoxFunction f) (i : Fin (n+1)) :
    Slice (marginal f i) := by
  have H {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :=
    chord_marginal ih hf hf hf ha hb hab (hf.chord ha hb hab) i
  refine ⟨fun _ => integral_nonneg (fun _ => hf.nn _),?_,
    ((split_integrable_iff f i).mpr hf.int).integral_prod_left, ?_⟩
  · intro x hx
    have h := marginal_line hf.off i x
    simpa [line, show ¬ |x| ≤ 1 from fun hu => hx (abs_le.mp hu)] using h.symm
  exact ⟨fun _ hx _ hy _ _ ha hb hab => (H ha hb hab _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hab => (H ha hb hab _ _ hx hy).2⟩

lemma mass_marginal {f : Density (n+1)} (hf : BoxFunction f) (i : Fin (n+1)) :
    mass (marginal f i) = ∫ x, f x := (integrate_split hf.int i).symm

theorem pl_box (n : ℕ) : PL n := by
  induction n with
  | zero =>
    intro f g h _ _ _ hf hg a b _ _ _ hc
    have he : (volume : Measure (V 0)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac _
    rw [he,integral_dirac] at hf hg
    rw [he,integral_dirac,integral_dirac,integral_dirac]
    obtain ⟨hn,hl⟩ := hc 0 0 hf hg
    simp only [smul_zero,add_zero] at hn hl
    exact (exp_le_exp.mpr hl).trans (exp_log hn).le
  | succ n ih =>
    intro f g h hf hg hh hp hq a b ha hb hab hc
    let i : Fin (n+1) := 0
    rw [← mass_marginal hf i] at hp
    rw [← mass_marginal hg i] at hq
    rw [← mass_marginal hf i,← mass_marginal hg i,← mass_marginal hh i]
    exact interpolate (project ih hf i) (project ih hg i) (project ih hh i) hp hq ha hb hab
      (chord_marginal ih hf hg hh ha hb hab hc i)

end Projection

theorem marginal_law_cube {n : ℕ} {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    (i : Fin (n+1)) : Law (marginal f i) := by
  have hm := Projection.project (Projection.pl_box n) (Projection.box_of_law hf ho) i
  exact ⟨hm.nn,marginal_mass hf i,hm.off,hm.lc⟩

end Diagonal.OneDim
