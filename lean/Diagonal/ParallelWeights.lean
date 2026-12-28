-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelCompare
public import Diagonal.ParallelLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

/-! Both F and its complement G are log-concave. Their products with
a translated tent obey Prékopa in the location of the tent and the
threshold in F. We pass these bounded continuous tests to the limit. -/

def k (h x : ℝ) := max 0 (h-|x|)
def F (x : ℝ) := Real.exp (min 0 x)
def G (x : ℝ) := 1-F x

structure Weight (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  nn : ∀ t, 0 ≤ w t
  le : ∀ t, w t ≤ 1
  lc : ∀ x y, 0 < w x → 0 < w y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    0 < w (a*x+b*y) ∧ a*Real.log (w x)+b*Real.log (w y) ≤ Real.log (w (a*x+b*y))

lemma k_bounds {h : ℝ} (hh : 0 < h) (x) : 0 ≤ k h x ∧ k h x ≤ h :=
  ⟨le_max_left _ _,max_le hh.le (sub_le_self _ (abs_nonneg _))⟩

lemma via_sum {x y z a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hz : a*x+b*y ≤ z) :
    0 < z ∧ a*Real.log x+b*Real.log y ≤ Real.log z := by
  have hp : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hs
  exact ⟨hp.trans_le hz,(strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hs).trans
    (Real.log_le_log hp hz)⟩

lemma k_weight {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) : Weight (k h) := by
  refine ⟨by unfold k; fun_prop,fun x => (k_bounds hh x).1,
    fun x => (k_bounds hh x).2.trans hh',?_⟩
  intro x y hx hy a b ha hb hs
  apply via_sum hx hy ha hb hs
  have he (x) (hx : 0 < k h x) : k h x = h-|x| := by
    unfold k at *
    exact max_eq_right (by grind)
  rw [he x hx,he y hy]
  apply le_trans _ (le_max_right _ _)
  have ht := abs_add_le (a*x) (b*y)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at ht
  linarith only [ht,congrArg (fun t => t*h) hs]

lemma F_weight : Weight F := by
  refine ⟨by unfold F; fun_prop,fun x => (Real.exp_pos _).le,
    fun x => Real.exp_le_one_iff.mpr (min_le_left _ _),?_⟩
  intro x y _ _ a b ha hb _
  refine ⟨Real.exp_pos _,?_⟩
  simp only [F,Real.log_exp]
  exact le_min (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (min_le_left _ _))
    (mul_nonpos_of_nonneg_of_nonpos hb (min_le_left _ _))) (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))

lemma G_weight : Weight G := by
  refine ⟨continuous_const.sub F_weight.cont,fun x => sub_nonneg.mpr (F_weight.le _),
    fun x => sub_le_self _ (F_weight.nn _),?_⟩
  intro x y hx hy a b ha hb hs
  apply via_sum hx hy ha hb hs
  have he (x) (hx : 0 < G x) : min 0 x = x := by
    apply min_eq_right
    by_contra! ht
    simp [G,F,min_eq_left ht.le] at hx
  simp only [G,F,he x hx,he y hy]
  have ht := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hs
  simp only [smul_eq_mul] at ht
  linarith only [hs,ht,Real.exp_le_exp.mpr (min_le_right 0 (a*x+b*y))]

def ker (w : ℝ → ℝ) (h r z t : ℝ) (x : Plane) := k h (x.2-t)*w (z-r*x.1)
def avg (P : Prob) (w : ℝ → ℝ) (h r z t : ℝ) := ∫ x, ker w h r z t x ∂M P

variable {w : ℝ → ℝ} {h : ℝ}
lemma ker_bound (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1) (r z t x) :
    0 ≤ ker w h r z t x ∧ ker w h r z t x ≤ 1 :=
  ⟨mul_nonneg ((k_weight hh hh').nn _) (hw.nn _),(mul_le_of_le_one_right ((k_weight hh hh').nn _) (hw.le _)).trans ((k_weight hh hh').le _)⟩

lemma ker_cont (hw : Weight w) (h r z t) : Continuous (ker w h r z t) := by
  unfold ker k
  exact Continuous.mul (by fun_prop) (hw.cont.comp (by fun_prop : Continuous
    (fun x : Plane => z-r*x.1)))

lemma ker_int (P : Prob) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1) (r z t) :
    Integrable (ker w h r z t) (M P) :=
  Integrable.of_bound (ker_cont hw _ _ _ _).aestronglyMeasurable 1 (.of_forall fun x => by
    have H := ker_bound hw hh hh' r z t x
    rw [Real.norm_of_nonneg H.1]; exact H.2)

def weighted (d : Data) (w : ℝ → ℝ) (h r z t : ℝ) (x : V (d.n+1)) :=
  ker w h r z t (d.pair x) * d.f x

lemma three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a*b*c) :
    0 < a ∧ 0 < b ∧ 0 < c := by
  exact ⟨lt_of_le_of_ne ha (by rintro rfl; simp at hp),
    lt_of_le_of_ne hb (by rintro rfl; simp at hp),lt_of_le_of_ne hc (by rintro rfl; simp at hp)⟩

lemma wchord (d : Data) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1)
    (r z t u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    Chord (weighted d w h r z t) (weighted d w h r u v)
      (weighted d w h r (a*z+b*u) (a*t+b*v)) a b := by
  intro x y hx hy
  have hk := k_weight hh hh'
  simp only [weighted,ker] at hx hy ⊢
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

lemma wbox (d : Data) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1) (r z t : ℝ) :
    BoxFunction (weighted d w h r z t) := by
  obtain ⟨C,hC⟩ := d.box.bound
  have hc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
      Chord (weighted d w h r z t) (weighted d w h r z t) (weighted d w h r z t) a b := by
    simpa only [← add_mul,hs,one_mul] using wchord d hw hh hh' r z t z t a b ha hb hs
  exact ⟨fun x => mul_nonneg (ker_bound hw hh hh' _ _ _ _).1 (d.law.nonneg _),
    fun x hx => by simp [weighted,d.cube _ hx],
    ((ker_cont hw _ _ _ _).comp d.cont).measurable.mul d.box.meas,⟨C,fun x =>
      (mul_le_of_le_one_left (d.law.nonneg x) (ker_bound hw hh hh' _ _ _ _).2).trans (hC x)⟩,
    fun _ hx _ hy _ _ ha hb hs => (hc ha hb hs _ _ hx hy).1,
    fun _ hx _ hy _ _ ha hb hs => (hc ha hb hs _ _ hx hy).2⟩

structure Limit (P : Prob) : Prop where
  std : Standard P
  conv : ∃ D : ℕ → Data, Tendsto (fun n => (D n).prob) atTop (𝓝 P)

variable {P : Prob}

lemma Limit.mix (H : Limit P) (hw : Weight w) (hh : 0 < h) (hh' : h ≤ 1)
    (r z t u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hx : 0 < avg P w h r z t) (hy : 0 < avg P w h r u v) :
    Real.exp (a*Real.log (avg P w h r z t)+b*Real.log (avg P w h r u v)) ≤
      avg P w h r (a*z+b*u) (a*t+b*v) := by
  obtain ⟨D,ht⟩ := H.conv
  have ht' (x y) : Tendsto (fun n => ∫ p, weighted (D n) w h r x y p) atTop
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
  exact pl_box _ (wbox _ hw hh hh' _ _ _) (wbox _ hw hh hh' _ _ _)
    (wbox _ hw hh hh' _ _ _) hn hn' ha hb hs (wchord _ hw hh hh' _ _ _ _ _ _ _ ha hb hs)

end Direct
end Diagonal.Parallel
