-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelCumul

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

open intervalIntegral

/-! Integrating a translated cumulative profile minus the untranslated
profile recovers its displacement. The symmetric integral is controlled
by twice the absolute displacement, so a finite first moment suffices. -/

def delta (n : ℕ) (s : ℝ) := ∫ z in Ioc (-(n:ℝ)) n, F (z+s) - F z

lemma delta_eq (n : ℕ) (s : ℝ) :
    delta n s = (∫ z in (0:ℝ)..s, F (z+n)) - ∫ z in (0:ℝ)..s, F (z-n) := by
  have hi (a b) := F_weight.cont.intervalIntegrable a b (μ := volume)
  have hs : Continuous (fun z => F (z+s)) := F_weight.cont.comp (continuous_id.add continuous_const)
  unfold delta
  rw [← integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n:ℝ) ≤ n),
    intervalIntegral.integral_sub (hs.intervalIntegrable _ _) (hi _ _),
    integral_comp_add_right F s,integral_comp_add_right F (n:ℝ),integral_comp_sub_right F (n:ℝ)]
  rw [zero_add,zero_sub,add_comm s,show s-n = -(n:ℝ)+s by ring]
  linarith only [integral_add_adjacent_intervals (hi (-n) (-n+s)) (hi _ (n+s)),
    integral_add_adjacent_intervals (hi (-n) n) (hi _ (n+s))]

lemma delta_bound (n : ℕ) (s : ℝ) : |delta n s| ≤ 2*|s| := by
  have aux (f : ℝ → ℝ) : |∫ z in (0:ℝ)..s, F (f z)| ≤ |s| := by
    simpa only [Real.norm_eq_abs,one_mul,sub_zero] using
      (norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
        (f := fun z => F (f z)) (fun z _ => by
          rw [Real.norm_of_nonneg (F_weight.nn _)]; exact F_weight.le _))
  rw [delta_eq]
  refine (abs_sub _ _).trans ?_
  linarith only [aux (fun z => z+n),aux (fun z => z-n)]

lemma delta_lim (s : ℝ) : Tendsto (fun n => delta n s) atTop (𝓝 s) := by
  have aux (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (b : ℝ)
      (hb : ∀ x, Tendsto (fun n => F (f n x)) atTop (𝓝 b)) :
      Tendsto (fun n => ∫ z in (0:ℝ)..s, F (f n z)) atTop (𝓝 (∫ _ in (0:ℝ)..s, b)) := by
    simp_rw [intervalIntegral_eq_integral_uIoc]
    apply Tendsto.const_smul
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (F_weight.cont.comp (hf n)).aestronglyMeasurable)
      (integrableOn_const (by simp : volume (uIoc (0:ℝ) s) ≠ ∞))
    · exact fun _ => .of_forall fun _ => by
        rw [Function.comp_apply,Real.norm_of_nonneg (F_weight.nn _)]; exact F_weight.le _
    exact .of_forall hb
  have ht := (aux (fun n z => z+n) (by intro; fun_prop) 1 (fun z =>
    F_high.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))).sub
    (aux (fun n z => z-n) (by intro; fun_prop) 0 (fun z =>
      F_low.comp (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop))))
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_zero,mul_one] at ht
  simp_rw [delta_eq]
  exact ht

variable {P : Prob} {h t v : ℝ}

lemma Limit.shift_limit (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t)
    (r d : ℝ) :
    Tendsto (fun n : ℕ => ∫ z in Ioc (-(n:ℝ)) n, avg P F h r (z+d) t - massK h * F z)
      atTop (𝓝 (massK h*d - slopeMean P h r t)) := by
  let K := fun x : Plane => k h (x.2-t)
  let S := fun x : Plane => d-r*x.1
  have hk : Continuous K := (k_weight hh hh').cont.comp (continuous_snd.sub continuous_const)
  have hs : Continuous S := by unfold S; fun_prop
  have hi : Integrable K (M P) := k_prob P hh hh' _
  have hi' : Integrable S (M P) := (integrable_const d).sub (H.std.int.const_mul r)
  let g := fun z (x : Plane) => K x*(F (z+S x)-F z)
  have hc : Continuous (Function.uncurry g) := by
    unfold g Function.uncurry
    have := F_weight.cont
    fun_prop
  have he (n : ℕ) : (∫ z in Ioc (-(n:ℝ)) n, avg P F h r (z+d) t - massK h * F z) =
      ∫ x, K x*delta n (S x) ∂M P := by
    have hgi : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc (-(n:ℝ)) n)).prod (M P)) := by
      refine (hi.comp_snd (volume.restrict (Ioc (-(n:ℝ)) n))).mono'
        hc.aestronglyMeasurable ?_
      filter_upwards with y
      change ‖K y.2 * (F (y.1+S y.2)-F y.1)‖ ≤ K y.2
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ K y.2 from (k_bounds hh _).1),Real.norm_eq_abs]
      apply mul_le_of_le_one_right (k_bounds hh _).1
      rw [abs_le]
      constructor <;> linarith only [F_weight.le (y.1+S y.2),F_weight.nn (y.1+S y.2),
        F_weight.nn y.1,F_weight.le y.1]
    have hx (z : ℝ) : avg P F h r (z+d) t - massK h * F z = ∫ x, g z x ∂M P := by
      rw [← H.mass hh hh' ht, ← MeasureTheory.integral_mul_const,avg,← MeasureTheory.integral_sub
        (ker_int P F_weight hh hh' _ _ _) (hi.mul_const _)]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      simp only [g,K,S,ker,show z+d-r*x.1 = z+(d-r*x.1) by ring,mul_sub]
    simp_rw [hx]
    rw [integral_integral_swap hgi]
    simp only [g,delta,MeasureTheory.integral_const_mul]
  simp_rw [he]
  have htarget : massK h*d - slopeMean P h r t = ∫ x, K x*S x ∂M P := by
    rw [← H.mass hh hh' ht,← MeasureTheory.integral_mul_const,slopeMean,
      ← MeasureTheory.integral_sub (hi.mul_const _) (k_mul hh hh' t (H.std.int.const_mul r))]
    simp only [K,S,mul_sub]
  rw [htarget]
  apply tendsto_integral_of_dominated_convergence (fun x => 2*|S x|) _
    (hi'.abs.const_mul 2)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
      rw [abs_of_nonneg ((k_weight hh hh').nn _)]; exact (k_weight hh hh').le _)).trans
        (delta_bound n _)
  · exact .of_forall fun x => (delta_lim (S x)).const_mul _
  intro n
  have hiδ : Continuous (fun x => delta n (S x)) := by
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
      (fun x => ((F_weight.cont.comp (continuous_id.add continuous_const)).sub
        F_weight.cont).aestronglyMeasurable) _ (integrable_const _)
    · exact .of_forall fun z => (F_weight.cont.comp (continuous_const.add hs)).sub continuous_const
    intro x
    filter_upwards with z
    change ‖F (z+S x)-F z‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [F_weight.le (z+S x),F_weight.nn (z+S x),
      F_weight.nn z,F_weight.le z]
  exact (hk.mul hiδ).aestronglyMeasurable

lemma Limit.move (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t)
    (hv : Valid h v) (r : ℝ) :
    ∃ d : ℝ, slopeMean P h r v = slopeMean P h r t + massK h*d ∧
      ∀ z, avg P F h r z t = avg P F h r (z+d) v := by
  obtain ⟨d,hd⟩ := translate (H.cumul hh hh' ht r) (H.cumul hh hh' hv r)
    (H.mid hh hh' ht hv r) (mass_pos hh)
  refine ⟨d,?_,hd⟩
  have h1 := H.shift_limit hh hh' ht r 0
  simp only [add_zero,mul_zero,hd] at h1
  have := tendsto_nhds_unique h1 (H.shift_limit hh hh' hv r d)
  linarith

end Direct
end Diagonal.Parallel
