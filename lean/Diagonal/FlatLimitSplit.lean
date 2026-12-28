-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Parallel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

open LogConcaveEntropy278 (densityMeasure)

/-! The weighted Prékopa argument from Lemma 2.3 with a general linear
projection. No lower bound on the correlation and no standardization of
the first coordinate enter this argument. -/

structure View where
  n : ℕ
  f : Density n
  law : IsLaw f
  cube : OnCube f
  pair : V n →ₗ[ℝ] Plane

namespace View
variable (d : View)
lemma cont : Continuous d.pair := d.pair.continuous_of_finiteDimensional
lemma combo (x y : V d.n) (a b : ℝ) (_hs : a+b=1) :
    d.pair (a • x + b • y) = a • d.pair x + b • d.pair y := by simp
lemma box : BoxFunction d.f := box_of_law d.law d.cube
def prob : Prob :=
  ⟨(densityMeasure volume d.f).map d.pair,
    (Measure.isProbabilityMeasure_map_iff d.cont.measurable.aemeasurable).mpr
      d.law.asLogLaw.law.prob⟩
lemma eval {g : Plane → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂M d.prob) = ∫ x, g (d.pair x) * d.f x := by
  change (∫ x, g x ∂(densityMeasure volume d.f).map d.pair) = _
  rw [integral_map d.cont.measurable.aemeasurable hg.aestronglyMeasurable]
  exact d.law.asLogLaw.law.integral _
end View

variable {w : ℝ → ℝ} {h : ℝ}
def tiltView (d : View) (w : ℝ → ℝ) (h r z t : ℝ) (x : V d.n) :=
  Direct.ker w h r z t (d.pair x) * d.f x

lemma view_chord (d : View) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1)
    (r z t u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    Chord (tiltView d w h r z t) (tiltView d w h r u v)
      (tiltView d w h r (a*z+b*u) (a*t+b*v)) a b := by
  intro x y hx hy
  have hk := k_weight hh hh'
  simp only [tiltView,Direct.ker] at hx hy ⊢
  obtain ⟨h₁,h₂,h₃⟩ := three (hk.nn _) (hw.nn _) (d.law.nonneg x) hx
  obtain ⟨h₄,h₅,h₆⟩ := three (hk.nn _) (hw.nn _) (d.law.nonneg y) hy
  have hA := hk.lc _ _ h₁ h₄ a b ha hb hs
  have hB := hw.lc _ _ h₂ h₅ a b ha hb hs
  have hC := d.box.chord ha hb hs x y h₃ h₆
  rw [d.combo x y _ _ hs]
  simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  rw [show a * (d.pair x).2+b * (d.pair y).2-(a*t+b*v) =
      a*((d.pair x).2-t)+b*((d.pair y).2-v) by ring,
    show a*z+b*u-r*(a*(d.pair x).1+b*(d.pair y).1) =
      a*(z-r*(d.pair x).1)+b*(u-r*(d.pair y).1) by ring]
  refine ⟨mul_pos (mul_pos hA.1 hB.1) hC.1,?_⟩
  rw [Real.log_mul (mul_pos h₁ h₂).ne' h₃.ne',Real.log_mul h₁.ne' h₂.ne',
    Real.log_mul (mul_pos h₄ h₅).ne' h₆.ne',Real.log_mul h₄.ne' h₅.ne',
    Real.log_mul (mul_pos hA.1 hB.1).ne' hC.1.ne',Real.log_mul hA.1.ne' hB.1.ne']
  linarith only [hA.2,hB.2,hC.2]

lemma view_box (d : View) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1) (r z t : ℝ) :
    BoxFunction (tiltView d w h r z t) := by
  obtain ⟨C,hC⟩ := d.box.bound
  have hc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
      Chord (tiltView d w h r z t) (tiltView d w h r z t) (tiltView d w h r z t) a b := by
    simpa only [← add_mul,hs,one_mul] using view_chord d hw hh hh' r z t z t a b ha hb hs
  exact ⟨fun x => mul_nonneg (ker_bound hw hh hh' _ _ _ _).1 (d.law.nonneg _),
    fun x hx => by simp [tiltView,d.cube _ hx],
    ((ker_cont hw _ _ _ _).comp d.cont).measurable.mul d.box.meas,⟨C,fun x =>
      (mul_le_of_le_one_left (d.law.nonneg x) (ker_bound hw hh hh' _ _ _ _).2).trans (hC x)⟩,
    fun _ hx _ hy _ _ ha hb hs => (hc ha hb hs _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hs => (hc ha hb hs _ _ hx hy).2⟩


structure Split (P : Prob) : Prop where
  unif : Uniform P
  int : Integrable Prod.fst (M P)
  centered : (∫ x, x.1 ∂M P) = 0
  cross : (∫ x, x.1*x.2 ∂M P) = 0
  conv : ∃ D : ℕ → View, Tendsto (fun n => (D n).prob) atTop (𝓝 P)

variable {P : Prob}

lemma Split.mix (H : Split P) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1)
    (r z t u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hx : 0 < avg P w h r z t) (hy : 0 < avg P w h r u v) :
    Real.exp (a*Real.log (avg P w h r z t)+b*Real.log (avg P w h r u v)) ≤
      avg P w h r (a*z+b*u) (a*t+b*v) := by
  obtain ⟨D,ht⟩ := H.conv
  have ht' (x y) : Tendsto (fun n => ∫ p, tiltView (D n) w h r x y p) atTop
      (𝓝 (avg P w h r x y)) := by
    refine (weak ht (ker_cont hw h r x y) 1 (fun p => ?_)).congr'
      (.of_forall fun n => (D n).eval (ker_cont hw _ _ _ _).measurable)
    have hi := ker_bound hw hh hh' r x y p
    rw [abs_of_nonneg hi.1]; exact hi.2
  apply le_of_tendsto_of_tendsto
    ((Real.continuous_exp.tendsto _).comp
      ((((ht' z t).log hx.ne').const_mul a).add (((ht' u v).log hy.ne').const_mul b)))
    (ht' _ _)
  filter_upwards [(ht' z t).eventually (lt_mem_nhds hx),(ht' u v).eventually (lt_mem_nhds hy)]
    with n hn hn'
  exact pl_box _ (view_box _ hw hh hh' _ _ _) (view_box _ hw hh hh' _ _ _)
    (view_box _ hw hh hh' _ _ _) hn hn' ha hb hs (view_chord _ hw hh hh' _ _ _ _ _ _ _ ha hb hs)


variable {t v : ℝ}
lemma Split.mass (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) :
    (∫ x, k h (x.2-t) ∂M P) = massK h := by
  have hk := k_weight hh hh'
  rw [H.unif (fun x => k h (x-t)) (hk.cont.comp (continuous_id.sub continuous_const))
    1 (fun x => by rw [abs_of_nonneg (hk.nn _)]; exact hk.le _)]
  have he (x : ℝ) : k h (x-t)*line x = k h (x-t)/2 := by
    by_cases hx : |x| ≤ 1
    · rw [line,ite_eq_left hx]; ring
    have hu : h ≤ |x-t| := by
      unfold Valid at ht
      linarith [abs_sub_abs_le_abs_sub x t]
    rw [show k h (x-t) = 0 from max_eq_left (sub_nonpos.mpr hu)]
    ring
  simp_rw [he,sub_eq_add_neg]
  rw [integral_div,integral_add_right_eq_self]
  rfl

lemma Split.cumul (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (r : ℝ) :
    Cumul (fun z => avg P Direct.F h r z t) (massK h) := by
  have hi := k_prob P hh hh' t
  have hj (z) := ker_int P F_weight hh hh' r z t
  have hk (x : Plane) := (k_bounds hh (x.2-t)).1
  have hm := H.mass hh hh' ht
  have hlow (z x) := (ker_bound F_weight hh hh' r z t x).1
  have hu (z x) : Direct.ker Direct.F h r z t x ≤ k h (x.2-t) :=
    mul_le_of_le_one_right (hk x) (F_weight.le _)
  have hv {l : Filter ℝ} [l.IsCountablyGenerated] {a : ℝ}
      (ha : Tendsto Direct.F l (𝓝 a)) (hl : ∀ b : ℝ, Tendsto (fun z => z-b) l l) :
      Tendsto (fun z => avg P Direct.F h r z t) l (𝓝 (massK h * a)) := by
    rw [← hm,← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence (fun x : Plane => k h (x.2-t))
      (.of_forall fun z => (hj z).aestronglyMeasurable)
      (.of_forall fun z => .of_forall fun x => by
        rw [Real.norm_of_nonneg (hlow z x)]; exact hu z x) hi
    exact .of_forall fun x => (ha.comp (hl _)).const_mul _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z
    apply (integral_pos_iff_support_of_nonneg (hlow z) (hj z)).mpr
    have hs := (integral_pos_iff_support_of_nonneg hk hi).mp (hm.symm ▸ mass_pos hh)
    apply hs.trans_le
    apply measure_mono
    intro x hx
    exact mul_ne_zero hx (Real.exp_pos _).ne'
  · exact fun z => (integral_mono (hj z) hi (hu z)).trans_eq hm
  · intro u v huv
    exact integral_mono (hj u) (hj v) (fun x => mul_le_mul_of_nonneg_left
      (F_mono (sub_le_sub_right huv _)) (hk x))
  · intro u v
    unfold avg
    rw [← integral_sub (hj u) (hj v)]
    have hbound := integral_mono ((hj u).sub' (hj v)).abs
      (integrable_const (μ := M P) |u-v|) (by
        intro x
        change |k h (x.2-t)*Direct.F (u-r*x.1)-k h (x.2-t)*Direct.F (v-r*x.1)| ≤ |u-v|
        rw [← mul_sub,abs_mul,abs_of_nonneg (hk x)]
        apply (mul_le_of_le_one_left (abs_nonneg _) ((k_weight hh hh').le _)).trans
        simpa using F_lip (u-r*x.1) (v-r*x.1))
    rw [integral_const,probReal_univ,one_smul] at hbound
    exact abs_integral_le_integral_abs.trans hbound
  · simpa using hv F_low (fun b => tendsto_atBot_add_const_right _ (-b) tendsto_id)
  · simpa using hv F_high (fun b => tendsto_atTop_add_const_right _ (-b) tendsto_id)

lemma Split.compl (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (r z : ℝ) :
    avg P Direct.G h r z t = massK h - avg P Direct.F h r z t := by
  unfold avg
  rw [← H.mass hh hh' ht,← integral_sub (k_prob P hh hh' t) (ker_int P F_weight hh hh' r z t)]
  apply integral_congr_ae
  filter_upwards with x
  unfold Direct.ker Direct.G
  ring

lemma Split.mid (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (hv : Valid h v)
    (r : ℝ) : Mid (fun z => avg P Direct.F h r z t) (fun z => avg P Direct.F h r z v)
      (fun z => avg P Direct.F h r z ((t+v)/2)) (massK h) := by
  intro x y
  have hm : Valid h ((t+v)/2) := by
    unfold Valid at *
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le t v]
  have aux {w : ℝ → ℝ} (hw : Weight w) :
      Real.sqrt (avg P w h r x t * avg P w h r y v) ≤ avg P w h r ((x+y)/2) ((t+v)/2) := by
    have nn (a b) : 0 ≤ avg P w h r a b :=
      integral_nonneg fun p => (ker_bound hw hh hh' _ _ _ p).1
    rcases (nn x t).eq_or_lt with h0|h0
    · rw [← h0,zero_mul,Real.sqrt_zero]; exact nn _ _
    rcases (nn y v).eq_or_lt with h1|h1
    · rw [← h1,mul_zero,Real.sqrt_zero]; exact nn _ _
    have hs := H.mix hw hh hh' r x t y v (1/2) (1/2) (by norm_num) (by norm_num)
      (by norm_num) h0 h1
    rw [show 1/2*x+1/2*y=(x+y)/2 by ring,show 1/2*t+1/2*v=(t+v)/2 by ring] at hs
    apply le_trans _ hs
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [Real.sq_sqrt (mul_pos h0 h1).le,sq,← Real.exp_add,
      show ∀ a b : ℝ, 1/2*a+1/2*b+(1/2*a+1/2*b)=a+b by intros; ring,
      Real.exp_add,Real.exp_log h0,Real.exp_log h1]
  have ha := aux G_weight
  rw [H.compl hh hh' ht,H.compl hh hh' hv,H.compl hh hh' hm] at ha
  exact ⟨aux F_weight,ha⟩

end Diagonal.FlatLimit
