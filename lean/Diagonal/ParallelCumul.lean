-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelWeights

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

def massK (h : ℝ) := (∫ t, k h t) / 2
def Valid (h t : ℝ) := |t| ≤ 1-h
def slopeMean (P : Prob) (h r t : ℝ) := ∫ x, k h (x.2-t)*(r*x.1) ∂M P

variable {h t v : ℝ} {P : Prob}

lemma k_int (h : ℝ) : Integrable (k h) := by
  have hc : Continuous (k h) := by unfold k; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -h) (b := h))
  intro x hx
  apply abs_le.mp
  exact le_of_not_gt fun h' => hx (max_eq_left (sub_nonpos.mpr h'.le))

lemma mass_pos (hh : 0 < h) : 0 < massK h := by
  apply half_pos
  apply (integral_pos_iff_support_of_nonneg (fun x => (k_bounds hh x).1) (k_int h)).mpr
  have hs : Ioo (-h) h ⊆ Function.support (k h) := fun x hx =>
    (lt_max_of_lt_right (sub_pos.mpr (abs_lt.mpr hx))).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (measure_mono hs)

lemma Limit.mass (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) :
    (∫ x, k h (x.2-t) ∂M P) = massK h := by
  have hk := k_weight hh hh'
  rw [H.std.unif (fun x => k h (x-t)) (hk.cont.comp (continuous_id.sub continuous_const))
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

lemma k_prob (P : Prob) (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) :
    Integrable (fun x => k h (x.2-t)) (M P) := by
  have hk := k_weight hh hh'
  exact Integrable.of_bound (hk.cont.comp (continuous_snd.sub continuous_const)).aestronglyMeasurable
    1 (.of_forall fun x => by rw [Real.norm_of_nonneg (hk.nn _)]; exact hk.le _)

lemma k_mul {X : Plane → ℝ} (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (hi : Integrable X (M P)) :
    Integrable (fun x => k h (x.2-t)*X x) (M P) := by
  have hk := k_weight hh hh'
  refine hi.norm.mono' ((hk.cont.comp (continuous_snd.sub continuous_const)).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (hk.nn _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hk.le _)

lemma F_mono : Monotone F := fun _ _ h => Real.exp_le_exp.mpr (min_le_min le_rfl h)

lemma F_lip (x y : ℝ) : |F x-F y| ≤ |x-y| := by
  have aux (x y : ℝ) (h : x ≤ y) : F y-F x ≤ y-x := by
    have h1 : min 0 y - min 0 x ≤ y-x := by grind
    have h2 := Real.add_one_le_exp (min 0 x - min 0 y)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h2
    unfold F
    have hx := Real.exp_le_one_iff.mpr (min_le_left 0 y)
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (min_le_min le_rfl h :
      min (0:ℝ) x ≤ min 0 y))]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (F_mono h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [aux _ _ h]
  rw [abs_of_nonneg (sub_nonneg.mpr (F_mono h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact aux _ _ h

lemma F_low : Tendsto F atBot (𝓝 0) := by
  refine Real.tendsto_exp_atBot.congr' ?_
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  simp [F,min_eq_right hx]
lemma F_high : Tendsto F atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [F,min_eq_left hx]

/-- As long as the tent stays inside the interval, its total mass is
fixed. Varying the threshold gives a cumulative profile of this mass. -/
lemma Limit.cumul (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (r : ℝ) :
    Cumul (fun z => avg P F h r z t) (massK h) := by
  have hi := k_prob P hh hh' t
  have hj (z) := ker_int P F_weight hh hh' r z t
  have hk (x : Plane) := (k_bounds hh (x.2-t)).1
  have hm := H.mass hh hh' ht
  have hlow (z x) := (ker_bound F_weight hh hh' r z t x).1
  have hu (z x) : ker F h r z t x ≤ k h (x.2-t) :=
    mul_le_of_le_one_right (hk x) (F_weight.le _)
  have hv {l : Filter ℝ} [l.IsCountablyGenerated] {a : ℝ}
      (ha : Tendsto F l (𝓝 a)) (hl : ∀ b : ℝ, Tendsto (fun z => z-b) l l) :
      Tendsto (fun z => avg P F h r z t) l (𝓝 (massK h * a)) := by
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
        change |k h (x.2-t)*F (u-r*x.1)-k h (x.2-t)*F (v-r*x.1)| ≤ |u-v|
        rw [← mul_sub,abs_mul,abs_of_nonneg (hk x)]
        apply (mul_le_of_le_one_left (abs_nonneg _) ((k_weight hh hh').le _)).trans
        simpa using F_lip (u-r*x.1) (v-r*x.1))
    rw [integral_const,probReal_univ,one_smul] at hbound
    exact abs_integral_le_integral_abs.trans hbound
  · simpa using hv F_low (fun b => tendsto_atBot_add_const_right _ (-b) tendsto_id)
  · simpa using hv F_high (fun b => tendsto_atTop_add_const_right _ (-b) tendsto_id)

lemma Limit.compl (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (r z : ℝ) :
    avg P G h r z t = massK h - avg P F h r z t := by
  unfold avg
  rw [← H.mass hh hh' ht,← integral_sub (k_prob P hh hh' t) (ker_int P F_weight hh hh' r z t)]
  apply integral_congr_ae
  filter_upwards with x
  unfold ker G
  ring

lemma Limit.mid (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (hv : Valid h v)
    (r : ℝ) : Mid (fun z => avg P F h r z t) (fun z => avg P F h r z v)
      (fun z => avg P F h r z ((t+v)/2)) (massK h) := by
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

end Direct
end Diagonal.Parallel
