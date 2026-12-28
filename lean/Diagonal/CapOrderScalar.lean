-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderShift
public import Diagonal.BoundedProjection

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

def LC (f : ℝ → ℝ) := ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

theorem box_lc {E : Set (ℝ × V n)} (hE : MeasurableSet E) (h : Convex ℝ E) :
    LC (fun t => ∫ x : V n, {y | (t,y) ∈ E}.indicator (cube n) x) := by
  let F := E.indicator (fun z => cube n z.2)
  have he (t : ℝ) (x : V n) : {y | (t,y) ∈ E}.indicator (cube n) x = F (t,x) := by
    by_cases hm : (t,x) ∈ E <;> simp [F,indicator,hm]
  simp_rw [he]
  have hc := cube_isLaw n
  apply BoxProjection.marginal (F:=F)
  · exact (hc.upper.measurable.comp measurable_snd).indicator hE
  · exact indicator_nonneg (fun x _ => hc.nonneg _)
  · intro t x hx
    simp [F,indicator,cube_off_Q x hx]
  · refine ⟨((2:ℝ)^n)⁻¹,fun z => ?_⟩
    by_cases hz : z.2 ∈ Q n
    · simp [F,indicator,cube_eq_on hz]; split <;> simp
    simp [F,indicator,cube_off_Q _ hz]
  have hp (z : ℝ × V n) : 0 < F z ↔ z ∈ E ∧ 0 < cube n z.2 := by
    by_cases hz : z ∈ E <;> simp [F,hz]
  have hd : Convex ℝ {z | 0 < F z} := by
    intro x hx y hy a b ha hb hab
    exact (hp _).mpr ⟨h ((hp x).mp hx).1 ((hp y).mp hy).1 ha hb hab,
      hc.concave.1 ((hp x).mp hx).2 ((hp y).mp hy).2 ha hb hab⟩
  refine ⟨hd,?_⟩
  intro x hx y hy a b ha hb hab
  have heq (z) (hz : 0 < F z) : F z = cube n z.2 := indicator_of_mem ((hp z).mp hz).1 _
  simp only [heq x hx, heq y hy, heq _ (hd hx hy ha hb hab)]
  exact hc.concave.2 ((hp x).mp hx).2 ((hp y).mp hy).2 ha hb hab

def sideMass (u : V n) (s : ℝ) := Linear.survival (cube n) u s
theorem proj_lc (u : V n) : LC (sideMass u) := by
  let E := {z : ℝ × V n | z.1 < u ⬝ᵥ z.2}
  have hm : MeasurableSet E := measurableSet_lt measurable_fst
    ((Envelope.dot_cont u).measurable.comp measurable_snd)
  apply box_lc hm
  intro x hx y hy a b ha hb hab
  change x.1 < u ⬝ᵥ x.2 at hx
  change y.1 < u ⬝ᵥ y.2 at hy
  change a*x.1 + b*y.1 < u ⬝ᵥ (a • x.2 + b • y.2)
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at hab
    simpa [← h,hab] using hy
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hb)

theorem P_lc (n : ℕ) : LC (P n) := by
  have h : P n = sideMass (fun _ : Fin n => 1) := by
    ext x
    rw [P_eq,← integral_indicator (side_meas _)]
    simp [sideMass,Linear.survival,Linear.mass,Linear.half,Linear.dot,side]
  rw [h]
  exact proj_lc _

theorem side_sum {u : V n} (_hu : u ⬝ᵥ u = 1) {r : ℝ} (hr : 0 ≤ r) :
    Crossing.avg ({x | |u ⬝ᵥ x| ≤ r}.indicator (fun _ => 1)) + 2 * sideMass u r = 1 := by
  let f := (Linear.half u r).indicator (cube n)
  have hi : Integrable f := Linear.half_int (cube_isLaw _) _ _
  have hf : Integrable (fun x => f (-x)) := hi.comp_neg
  let E := {x | |u ⬝ᵥ x| ≤ r}
  have hm : MeasurableSet E := measurableSet_le (Envelope.dot_cont u).abs.measurable measurable_const
  have hv : Crossing.avg (E.indicator (fun _ => 1)) = ∫ x, E.indicator (cube n) x := by
    unfold Crossing.avg
    simp only [← Set.indicator_mul_left,one_mul]
  rw [hv]
  have he : sideMass u r = ∫ x, f x := rfl
  rw [he,two_mul]
  conv_lhs => rhs; rhs; rw [← integral_neg_eq_self f volume]
  have hif : Integrable (fun x => f x + f (-x)) := hi.add hf
  rw [← integral_add hi hf, ← integral_add ((cube_isLaw n).integrable.indicator hm) hif,
    ← (cube_isLaw n).mass]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have h1 : x ∈ Linear.half u r ↔ r < u ⬝ᵥ x := Iff.rfl
  have h2 : -x ∈ Linear.half u r ↔ r < -(u ⬝ᵥ x) := by
    change r < u ⬝ᵥ -x ↔ _
    rw [dotProduct_neg]
  dsimp only
  unfold f
  rcases le_or_gt |u ⬝ᵥ x| r with h|h
  · rw [indicator_of_mem (show x ∈ E from h),indicator_of_notMem (mt h1.mp
      (not_lt.mpr (le_abs_self _ |>.trans h))),indicator_of_notMem (mt h2.mp
      (not_lt.mpr (neg_le_abs _ |>.trans h))),add_zero,add_zero]
  rw [indicator_of_notMem (show x ∉ E from not_le.mpr h),zero_add]
  rcases lt_abs.mp h with hx|hx
  · rw [indicator_of_mem (h1.mpr hx),indicator_of_notMem (mt h2.mp (by linarith)),add_zero]
  · rw [indicator_of_mem (h2.mpr (by linarith)),indicator_of_notMem (mt h1.mp (by linarith)),
      cube_neg,zero_add]

theorem side_zero {u : V n} (hu : u ⬝ᵥ u = 1) : sideMass u 0 = 1/2 := by
  have h := side_sum hu (le_refl 0)
  have he : Crossing.avg ({x | |u ⬝ᵥ x| ≤ (0:ℝ)}.indicator (fun _ => 1)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Envelope.ae_dot_ne hu 0] with x hx
    simp [indicator,hx]
  linarith

theorem small_ball : SmallBall := by
  intro ε hε
  let c : ℝ := 1/1000000
  let g := fun a : ℝ => Real.exp ((1-a)*Real.log (1/2) + a*Real.log c)
  have hg : Continuous g := by unfold g; fun_prop
  have he : g 0 = 1/2 := by simp only [g,sub_zero,one_mul,zero_mul,add_zero,Real.exp_log (by norm_num : (0:ℝ) < 1/2)]
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (1/2)) := he ▸ hg.continuousWithinAt (x:=0) (s:=Ioi 0)
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hl : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 := Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨a,ha,hu,hl⟩ := (hp.and (hl.and (ht.eventually_const_lt (show 1/2-ε/2 < (1:ℝ)/2 by linarith)))).exists
  change 0 < a at ha
  refine ⟨a*(1/2000),by positivity,?_⟩
  intro n u hv
  have h1 : c ≤ sideMass u (1/2000) := Linear.half_mass u hv
  have hc : 0 < c := by unfold c; norm_num
  have h0 : 0 < sideMass u 0 := by rw [side_zero hv]; norm_num
  have hq := proj_lc u
  have hm := hq.2 (x:=0) (y:=1/2000) h0 (hc.trans_le h1) (sub_nonneg.mpr hu.le) ha.le (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,side_zero hv] at hm
  have hp := hq.1 (x:=0) (y:=1/2000) h0 (hc.trans_le h1) (sub_nonneg.mpr hu.le) ha.le (by ring)
  change 0 < sideMass u _ at hp
  simp only [smul_eq_mul,mul_zero,zero_add] at hp
  have hg' : g a ≤ sideMass u (a*(1/2000)) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) hp,Real.log_exp]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hc h1) ha.le)).trans hm
  linarith [side_sum hv (show 0 ≤ a*(1/2000) by positivity)]


def density (m : ℕ) (x : ℝ) := -2 * dP m x

theorem density_lc (m : ℕ) : LC (density m) := by
  let E := {z : ℝ × V (m-1) | z.1-1 < ∑ i, z.2 i ∧ (∑ i, z.2 i) ≤ z.1+1}
  have hm : MeasurableSet E := by
    change MeasurableSet ({z : ℝ × V (m-1) | z.1-1 < ∑ i, z.2 i} ∩ {z | (∑ i, z.2 i) ≤ z.1+1})
    apply MeasurableSet.inter
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have he : density m = (fun t => ∫ x : V (m-1), {y | (t,y) ∈ E}.indicator (cube (m-1)) x) := by
    ext t
    have h (x : V (m-1)) : {y | (t,y) ∈ E}.indicator (cube (m-1)) x =
        (side (t-1)).indicator (cube (m-1)) x - (side (t+1)).indicator (cube (m-1)) x := by
      simp only [E,indicator,side,mem_ofPred]
      split_ifs <;> grind
    have hi := (cube_isLaw (m-1)).integrable
    simp_rw [h]
    rw [integral_sub (hi.indicator (side_meas _)) (hi.indicator (side_meas _)),
      integral_indicator (side_meas _),integral_indicator (side_meas _),
      density,dP,diff,P_eq,P_eq]
    ring
  rw [he]
  apply box_lc hm
  intro x hx y hy a b ha hb hab
  simp only [E,mem_ofPred,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at *
  constructor
  · rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at hab
      simpa [← h,hab] using hy.1
    linarith only [mul_lt_mul_of_pos_left hx.1 h,mul_le_mul_of_nonneg_left hy.1.le hb,hab]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb,hab]

end Diagonal.Transition.CapOrder
