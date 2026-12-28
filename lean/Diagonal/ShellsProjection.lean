-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsCounts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open Affinity OneDim.Projection

/-- Pointwise control is needed even for the sections at exceptional parameters. -/
structure Bounded (R : ℝ) (f : Density n) : Prop where
  pos : 0 < R
  nn : ∀ x, 0 ≤ f x
  off : ∀ x, 0 < f x → ∀ j, |x j| ≤ R
  meas : Measurable f
  bound : ∃ C, ∀ x, f x ≤ C
  lc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

theorem body_bounded {K : Set (V n)} (hK : Body K) : ∃ R, Bounded R (uniform K) := by
  obtain ⟨M,hM⟩ := hK.1.isBounded.exists_norm_le
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hK.isLaw.nonneg, ?_,
    hK.isLaw.upper.measurable, ⟨(volume.real K)⁻¹, fun x => ?_⟩, hK.isLaw.concave⟩
  · intro x hx j
    have hk : x ∈ K := by by_contra h; simp [uniform,h] at hx
    simpa using (norm_le_pi_norm x j).trans ((hM x hk).trans (le_max_left M 1))
  by_cases hx : x ∈ K <;> simp [uniform,hx,hK.volume_pos.le]

variable {f g h : Density n} {R : ℝ}

theorem Bounded.slice {F : Density (n+1)} (hf : Bounded R F) (i : Fin (n+1)) (t : ℝ) :
    Bounded R (sectionAt F i t) := by
  obtain ⟨C,hC⟩ := hf.bound
  have hc : Continuous (fun y : V n => (i.insertNth t y : V (n+1))) := by
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨continuous_const, fun j => continuous_apply j⟩
  refine ⟨hf.pos, fun _ => hf.nn _, fun x hx j => ?_, hf.meas.comp hc.measurable,
    ⟨C, fun x => hC _⟩, ?_⟩
  · simpa using hf.off _ hx (i.succAbove j)
  have chord {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Chord (sectionAt F i t) (sectionAt F i t) (sectionAt F i t) a b := by
    have c : Chord F F F a b :=
      fun _ _ hx hy => ⟨hf.lc.1 hx hy ha hb hab,hf.lc.2 hx hy ha hb hab⟩
    simpa only [← add_mul,hab,one_mul] using c.sectionAt i t t
  exact ⟨fun _ hx _ hy _ _ ha hb hab => (chord ha hb hab _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hab => (chord ha hb hab _ _ hx hy).2⟩

theorem Bounded.int (hf : Bounded R f) : Integrable f := by
  obtain ⟨C,hC⟩ := hf.bound
  let S : Set (V n) := Icc (fun _ => -R) (fun _ => R)
  have hi : IntegrableOn (fun _ : V n => C) S := integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (hi.integrable_indicator measurableSet_Icc).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hf.nn x)]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hC _
  rw [indicator_of_notMem hx]
  exact le_of_not_gt (fun h => hx ⟨fun j => (abs_le.mp (hf.off x h j)).1,
    fun j => (abs_le.mp (hf.off x h j)).2⟩)

theorem Bounded.dilate (hf : Bounded R f) : BoxFunction (fun x => f (R • x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨fun _ => hf.nn _, ?_, hf.meas.comp (by fun_prop), ⟨C, fun _ => hC _⟩, ?_⟩
  · intro x hx
    refine le_antisymm (le_of_not_gt (fun hp => hx (fun j => ?_))) (hf.nn _)
    have h := hf.off _ hp j
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hf.pos] at h
    exact (mul_le_mul_iff_right₀ hf.pos).mp (h.trans_eq (mul_one _).symm)
  have he (x y : V n) (a b : ℝ) :
      R • (a • x + b • y) = a • R • x + b • R • y := by
    rw [smul_add, smul_comm R a, smul_comm R b]
  constructor
  · intro x hx y hy a b ha hb hab
    change 0 < f _
    rw [he]
    exact hf.lc.1 hx hy ha hb hab
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [he]
  exact hf.lc.2 hx hy ha hb hab

theorem bounded_pl (hf : Bounded R f) (hg : Bounded R g) (hh : Bounded R h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hc : Chord f g h a b)
    (hp : 0 < ∫ x, f x) (hq : 0 < ∫ x, g x) :
    0 < (∫ x, h x) ∧
    a * Real.log (∫ x, f x) + b * Real.log (∫ x, g x) ≤ Real.log (∫ x, h x) := by
  let D := |(R ^ Module.finrank ℝ (V n))⁻¹|
  have hR := hf.pos
  have hd : 0 < D := by unfold D; positivity
  have he (F : Density n) : (∫ x, F (R • x)) = D * ∫ x, F x :=
    Measure.integral_comp_smul volume F R
  have hc' : Chord (fun x => f (R • x)) (fun x => g (R • x)) (fun x => h (R • x)) a b := by
    intro x y hx hy
    dsimp only
    rw [smul_add, smul_comm R a, smul_comm R b]
    exact hc _ _ hx hy
  have ht := pl_box n hf.dilate hg.dilate hh.dilate
    (by rw [he]; exact mul_pos hd hp) (by rw [he]; exact mul_pos hd hq) ha hb hab hc'
  simp only [he] at ht
  have hpos := pos_of_mul_pos_right ((Real.exp_pos _).trans_le ht) hd.le
  have hl := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp, Real.log_mul hd.ne' hp.ne', Real.log_mul hd.ne' hq.ne',
    Real.log_mul hd.ne' hpos.ne'] at hl
  exact ⟨hpos,by linarith only [hl,congrArg (fun z => z * Real.log D) hab]⟩

theorem marginal_lc {F : Density (n+1)} (hf : Bounded R F) (i : Fin (n+1)) :
    ConcaveOn ℝ {t | 0 < marginal F i t} (fun t => Real.log (marginal F i t)) := by
  have H {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (t u : ℝ)
      (ht : 0 < marginal F i t) (hu : 0 < marginal F i u) :
      0 < marginal F i (a*t+b*u) ∧
      a*Real.log (marginal F i t) + b*Real.log (marginal F i u) ≤
        Real.log (marginal F i (a*t+b*u)) := by
    have c : Chord F F F a b :=
      fun _ _ hx hy => ⟨hf.lc.1 hx hy ha hb hab,hf.lc.2 hx hy ha hb hab⟩
    exact bounded_pl (hf.slice i t) (hf.slice i u) (hf.slice i _) ha hb hab
      (c.sectionAt i t u) ht hu
  exact ⟨fun _ hx _ hy _ _ ha hb hab => (H ha hb hab _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hab => (H ha hb hab _ _ hx hy).2⟩

end Diagonal.Match.Shells
