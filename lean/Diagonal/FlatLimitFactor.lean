-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitSplit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {h t v : ℝ} {P : Prob}

lemma Split.shift_limit (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t)
    (r d : ℝ) :
    Tendsto (fun n : ℕ => ∫ z in Ioc (-(n:ℝ)) n, avg P Direct.F h r (z+d) t - massK h * Direct.F z)
      atTop (𝓝 (massK h*d - slopeMean P h r t)) := by
  let K := fun x : Plane => k h (x.2-t)
  let S := fun x : Plane => d-r*x.1
  have hk : Continuous K := (k_weight hh hh').cont.comp (continuous_snd.sub continuous_const)
  have hs : Continuous S := by unfold S; fun_prop
  have hi : Integrable K (M P) := k_prob P hh hh' _
  have hi' : Integrable S (M P) := (integrable_const d).sub (H.int.const_mul r)
  let g := fun z (x : Plane) => K x*(Direct.F (z+S x)-Direct.F z)
  have hc : Continuous (Function.uncurry g) := by
    unfold g Function.uncurry
    have := F_weight.cont
    fun_prop
  have he (n : ℕ) : (∫ z in Ioc (-(n:ℝ)) n, avg P Direct.F h r (z+d) t - massK h * Direct.F z) =
      ∫ x, K x*delta n (S x) ∂M P := by
    have hgi : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc (-(n:ℝ)) n)).prod (M P)) := by
      refine (hi.comp_snd (volume.restrict (Ioc (-(n:ℝ)) n))).mono'
        hc.aestronglyMeasurable ?_
      filter_upwards with y
      change ‖K y.2 * (Direct.F (y.1+S y.2)-Direct.F y.1)‖ ≤ K y.2
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ K y.2 from (k_bounds hh _).1),Real.norm_eq_abs]
      apply mul_le_of_le_one_right (k_bounds hh _).1
      rw [abs_le]
      constructor <;> linarith only [F_weight.le (y.1+S y.2),F_weight.nn (y.1+S y.2),
        F_weight.nn y.1,F_weight.le y.1]
    have hx (z : ℝ) : avg P Direct.F h r (z+d) t - massK h * Direct.F z = ∫ x, g z x ∂M P := by
      rw [← H.mass hh hh' ht, ← MeasureTheory.integral_mul_const,avg,← MeasureTheory.integral_sub
        (ker_int P F_weight hh hh' _ _ _) (hi.mul_const _)]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      simp only [g,K,S,Direct.ker,show z+d-r*x.1 = z+(d-r*x.1) by ring,mul_sub]
    simp_rw [hx]
    rw [integral_integral_swap hgi]
    simp only [g,delta,MeasureTheory.integral_const_mul]
  simp_rw [he]
  have htarget : massK h*d - slopeMean P h r t = ∫ x, K x*S x ∂M P := by
    rw [← H.mass hh hh' ht,← MeasureTheory.integral_mul_const,slopeMean,
      ← MeasureTheory.integral_sub (hi.mul_const _) (k_mul hh hh' t (H.int.const_mul r))]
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
    change ‖Direct.F (z+S x)-Direct.F z‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [F_weight.le (z+S x),F_weight.nn (z+S x),
      F_weight.nn z,F_weight.le z]
  exact (hk.mul hiδ).aestronglyMeasurable

lemma Split.move (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t)
    (hv : Valid h v) (r : ℝ) :
    ∃ d : ℝ, slopeMean P h r v = slopeMean P h r t + massK h*d ∧
      ∀ z, avg P Direct.F h r z t = avg P Direct.F h r (z+d) v := by
  obtain ⟨d,hd⟩ := translate (H.cumul hh hh' ht r) (H.cumul hh hh' hv r)
    (H.mid hh hh' ht hv r) (mass_pos hh)
  refine ⟨d,?_,hd⟩
  have h1 := H.shift_limit hh hh' ht r 0
  simp only [add_zero,mul_zero,hd] at h1
  have := tendsto_nhds_unique h1 (H.shift_limit hh hh' hv r d)
  linarith

/-- At two equal cumulative heights the inequalities for Direct.F and Direct.G
give equality at every interpolated point. -/
lemma Split.same (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (hv : Valid h v)
    {r z u a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (he : avg P Direct.F h r z t = avg P Direct.F h r u v) :
    avg P Direct.F h r z t = avg P Direct.F h r (a*z+b*u) (a*t+b*v) := by
  have aux {w : ℝ → ℝ} (hw : Weight w) (he' : avg P w h r z t = avg P w h r u v) :
      avg P w h r z t ≤ avg P w h r (a*z+b*u) (a*t+b*v) := by
    by_cases hf : 0 < avg P w h r z t
    · have H' := H.mix hw hh hh' r z t u v a b ha hb hs hf (hf.trans_eq he')
      rwa [← he',← add_mul,hs,one_mul,Real.exp_log hf] at H'
    exact (not_lt.mp hf).trans (integral_nonneg (fun _ => (ker_bound hw hh hh' _ _ _ _).1))
  apply le_antisymm (aux F_weight he)
  have hl := aux G_weight (by rw [H.compl hh hh' ht,H.compl hh hh' hv,he])
  rw [H.compl hh hh' ht,H.compl hh hh' (ht.combo hv ha hb hs)] at hl
  linarith only [hl]

lemma Split.mean_combo (H : Split P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t)
    (hv : Valid h v) (r : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    slopeMean P h r (a*t+b*v) = a*slopeMean P h r t+b*slopeMean P h r v := by
  obtain ⟨d,hd,he⟩ := H.move hh hh' ht hv r
  have h1 := H.shift_limit hh hh' ht r 0
  have hx (z : ℝ) : avg P Direct.F h r z t = avg P Direct.F h r (z+b*d) (a*t+b*v) := by
    rw [show z+b*d = a*z+b*(z+d) by linarith only [congrArg (fun u => u*z) hs]]
    exact H.same hh hh' ht hv ha hb hs (he z)
  simp only [add_zero,mul_zero,hx] at h1
  have hh₁ := tendsto_nhds_unique h1
    (H.shift_limit hh hh' (ht.combo hv ha hb hs) r (b*d))
  linarith only [hh₁,congrArg (fun x => b*x) hd,congrArg (fun x => x*slopeMean P h r t) hs]

lemma Split.mean_affine (H : Split P) (hh : 0 < h) (hh' : h < 1) (r : ℝ) :
    ∃ A B : ℝ, ∀ t, Valid h t → slopeMean P h r t = A+B*t := by
  let s := 1-h
  have hs : 0 < s := sub_pos.mpr hh'
  let f := slopeMean P h r
  refine ⟨(f (-s)+f s)/2,(f s-f (-s))/(2*s),?_⟩
  intro t ht
  have ht' : |t| ≤ s := ht
  rw [abs_le] at ht'
  let a := (s-t)/(2*s)
  let b := (s+t)/(2*s)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hc : a+b=1 := by unfold a b; field_simp; ring
  have hd : a*(-s)+b*s=t := by unfold a b; field_simp; ring
  have hu : Valid h s := (abs_of_pos hs).le
  have hv : Valid h (-s) := (abs_neg _).le.trans hu
  have hm := H.mean_combo hh hh'.le hv hu r ha hb hc
  rw [hd] at hm
  rw [hm]
  unfold f a b
  field_simp
  ring

/-- Test the affine tent averages against 1 and t. In the limit both
coefficients vanish by centering and zero cross moment. -/
lemma Split.orthogonal (H : Split P) (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x.2*(r*x.1) ∂M P) = 0 := by
  let X := fun x : Plane => r*x.1
  have hc : Continuous X := by unfold X; fun_prop
  have hi : Integrable X (M P) := H.int.const_mul _
  have hl := response_lim H.unif hc hi hf
  have h₁ := response_lim H.unif hc hi (f := fun _ => (1:ℝ)) continuous_const
  have h₂ := response_lim H.unif hc hi (f := fun x => x) continuous_id
  have hz₁ : (∫ x, (1:ℝ)*X x ∂M P) = 0 := by
    simp only [X,one_mul,integral_const_mul,H.centered,mul_zero]
  have hz₂ : (∫ x, x.2*X x ∂M P) = 0 := by
    simp only [X,show ∀ x : Plane, x.2*(r*x.1) = r*(x.1*x.2) by intro; ring,
      integral_const_mul,H.cross,mul_zero]
  rw [hz₁] at h₁
  rw [hz₂] at h₂
  have ht := ((h₁.div_const 2).mul_const (∫ t, f t ∂vol)).add
    ((h₂.const_mul (3/2)).mul_const (∫ t, f t*t ∂vol))
  simp only [zero_div,zero_mul,mul_zero,add_zero] at ht
  apply tendsto_nhds_unique hl
  apply ht.congr'
  filter_upwards [small_h] with h hh
  obtain ⟨a,b,he⟩ := H.mean_affine hh.1 hh.2 r
  have ha (t) (ht : t ∈ Direct.J) : response P X h t = normK h*a + (normK h*b*(1-h))*t := by
    change normK h * slopeMean P h r ((1-h)*t) = _
    rw [he _ (scaled hh.2 ht)]
    ring
  have hb := eval_coeffs ha
  exact ((eval_linear hf ha).trans (by rw [hb.1,hb.2])).symm

lemma Split.flat (H : Split P) {h : ℝ} (hh : 0 < h) (hh' : h < 1) {t v : ℝ}
    (ht : Valid h t) (hv : Valid h v) (r z : ℝ) :
    avg P Direct.F h r z t = avg P Direct.F h r z v := by
  obtain ⟨d,hd,he⟩ := H.move hh hh'.le ht hv r
  have hz (u : ℝ) : slopeMean P h r u = 0 :=
    H.orthogonal r (f := fun t => k h (t-u))
      ((k_weight hh hh'.le).cont.comp (continuous_id.sub continuous_const))
  rw [hz v,hz t,zero_add] at hd
  have hd' := (mul_eq_zero.mp hd.symm).resolve_left (mass_pos hh).ne'
  simpa only [hd',add_zero] using he z

/-- Splitting for the precise tests used at the endpoint. Once the
tent means vanish, the translation is zero at each fixed radius. The
normalized profiles are then constant and their limits factor. -/
lemma Split.taper_product (H : Split P) (r b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, taper r b x.1 * f x.2 ∂M P) =
      (∫ x, taper r b x.1 ∂M P) * (∫ t, f t * line t) := by
  let X := fun x : Plane => taper r b x.1
  have hc : Continuous X := (taper_cont r b).comp continuous_fst
  have hi : Integrable X (M P) := Integrable.of_bound hc.aestronglyMeasurable 1
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (taper_pos _ _ _).le]
      exact taper_one _ _ _)
  have hl := response_lim H.unif hc hi hf
  have ht := (response_lim H.unif hc hi (f := fun _ => (1:ℝ)) continuous_const).mul_const
    (∫ t, f t * line t)
  have hlim : (∫ x, f x.2 * X x ∂M P) = (∫ x, (1:ℝ)*X x ∂M P) * (∫ t, f t * line t) := by
    apply tendsto_nhds_unique hl
    apply ht.congr'
    filter_upwards [small_h] with h hh
    let A := normK h * avg P Direct.F h r b 0
    have ha (t) (ht : t ∈ Direct.J) : response P X h t = A+0*t := by
      rw [zero_mul,add_zero]
      change normK h * avg P Direct.F h r b ((1-h)*t) = _
      rw [H.flat hh.1 hh.2 (scaled hh.2 ht) (v := 0)
        (by unfold Valid; rw [abs_zero]; linarith [hh.2])]
    rw [eval_linear continuous_const ha,eval_linear hf ha,scalar0,line_int]
    ring
  simp only [one_mul] at hlim
  rw [← hlim]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

end Diagonal.FlatLimit
