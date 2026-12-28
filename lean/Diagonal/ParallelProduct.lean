-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelWindow
public import Diagonal.ParallelAffine
public import Diagonal.ParallelProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

lemma scalar0 : (∫ _ : ℝ, (1:ℝ) ∂vol) = 2 := by
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
  norm_num

lemma scalar1 : (∫ x, x ∂vol) = 0 := by
  unfold vol J
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_id]
  norm_num

lemma scalar2 : (∫ x, x*x ∂vol) = 2/3 := by
  simp only [← sq]
  unfold vol J
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_pow]
  norm_num

lemma line_int (f : ℝ → ℝ) : (∫ x, f x * line x) = (∫ x, f x ∂vol)/2 := by
  rw [← integral_indicator measurableSet_Icc,← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  unfold line
  by_cases ht : t ∈ J
  · rw [ite_eq_left (abs_le.mpr ht),indicator_of_mem ht]; ring
  rw [ite_eq_right (show ¬ |t| ≤ 1 from fun h => ht (abs_le.mp h)),indicator_of_notMem ht]
  ring

lemma eval_linear {f R : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (he : ∀ t ∈ J, R t = a+b*t) :
    (∫ t, f t * R t ∂vol) = a*(∫ t, f t ∂vol) + b*(∫ t, f t*t ∂vol) := by
  have hi : Integrable f vol := hf.continuousOn.integrableOn_Icc
  have hj : Integrable (fun t => f t*t) vol := (hf.mul continuous_id).continuousOn.integrableOn_Icc
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul a) (hj.const_mul b)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [he t ht]; ring

lemma eval_coeffs {R : ℝ → ℝ} {a b : ℝ} (he : ∀ t ∈ J, R t = a+b*t) :
    a = (∫ t, (1:ℝ) * R t ∂vol)/2 ∧ b = (3/2)*(∫ t, t * R t ∂vol) := by
  constructor
  · rw [eval_linear continuous_const he,scalar0]
    simp only [one_mul,scalar1]; ring
  rw [eval_linear (f := fun x => x) continuous_id he,scalar1,scalar2]
  ring

lemma small_h : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 :=
  Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))

variable {P : Prob}

lemma scaled {h : ℝ} (hh : h < 1) {t : ℝ} (ht : t ∈ J) : Valid h ((1-h)*t) := by
  unfold Valid
  rw [abs_mul,abs_of_pos (sub_pos.mpr hh)]
  exact mul_le_of_le_one_right (sub_pos.mpr hh).le (abs_le.mpr ht)

/-- Test the affine tent averages against 1 and t. In the limit both
coefficients vanish by centering and zero cross moment. -/
lemma Limit.orthogonal (H : Limit P) (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x.2*(r*x.1) ∂M P) = 0 := by
  let X := fun x : Plane => r*x.1
  have hc : Continuous X := by unfold X; fun_prop
  have hi : Integrable X (M P) := H.std.int.const_mul _
  have hl := response_lim H.std.unif hc hi hf
  have h₁ := response_lim H.std.unif hc hi (f := fun _ => (1:ℝ)) continuous_const
  have h₂ := response_lim H.std.unif hc hi (f := fun x => x) continuous_id
  have hz₁ : (∫ x, (1:ℝ)*X x ∂M P) = 0 := by
    simp only [X,one_mul,integral_const_mul,H.std.centered,mul_zero]
  have hz₂ : (∫ x, x.2*X x ∂M P) = 0 := by
    simp only [X,show ∀ x : Plane, x.2*(r*x.1) = r*(x.1*x.2) by intro; ring,
      integral_const_mul,H.std.cross,mul_zero]
  rw [hz₁] at h₁
  rw [hz₂] at h₂
  have ht := ((h₁.div_const 2).mul_const (∫ t, f t ∂vol)).add
    ((h₂.const_mul (3/2)).mul_const (∫ t, f t*t ∂vol))
  simp only [zero_div,zero_mul,mul_zero,add_zero] at ht
  apply tendsto_nhds_unique hl
  apply ht.congr'
  filter_upwards [small_h] with h hh
  obtain ⟨a,b,he⟩ := H.mean_affine hh.1 hh.2 r
  have ha (t) (ht : t ∈ J) : response P X h t = normK h*a + (normK h*b*(1-h))*t := by
    change normK h * slopeMean P h r ((1-h)*t) = _
    rw [he _ (scaled hh.2 ht)]
    ring
  have hb := eval_coeffs ha
  exact ((eval_linear hf ha).trans (by rw [hb.1,hb.2])).symm

lemma Limit.flat (H : Limit P) {h : ℝ} (hh : 0 < h) (hh' : h < 1) {t v : ℝ}
    (ht : Valid h t) (hv : Valid h v) (r z : ℝ) :
    avg P F h r z t = avg P F h r z v := by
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
lemma Limit.taper_product (H : Limit P) (r b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, taper r b x.1 * f x.2 ∂M P) =
      (∫ x, taper r b x.1 ∂M P) * (∫ t, f t * line t) := by
  let X := fun x : Plane => taper r b x.1
  have hc : Continuous X := (taper_cont r b).comp continuous_fst
  have hi : Integrable X (M P) := Integrable.of_bound hc.aestronglyMeasurable 1
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (taper_pos _ _ _).le]
      exact taper_one _ _ _)
  have hl := response_lim H.std.unif hc hi hf
  have ht := (response_lim H.std.unif hc hi (f := fun _ => (1:ℝ)) continuous_const).mul_const
    (∫ t, f t * line t)
  have hlim : (∫ x, f x.2 * X x ∂M P) = (∫ x, (1:ℝ)*X x ∂M P) * (∫ t, f t * line t) := by
    apply tendsto_nhds_unique hl
    apply ht.congr'
    filter_upwards [small_h] with h hh
    let A := normK h * avg P F h r b 0
    have ha (t) (ht : t ∈ J) : response P X h t = A+0*t := by
      rw [zero_mul,add_zero]
      change normK h * avg P F h r b ((1-h)*t) = _
      rw [H.flat hh.1 hh.2 (scaled hh.2 ht) (v := 0)
        (by unfold Valid; rw [abs_zero]; linarith [hh.2])]
    rw [eval_linear continuous_const ha,eval_linear hf ha,scalar0,line_int]
    ring
  simp only [one_mul] at hlim
  rw [← hlim]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

end Direct
end Diagonal.Parallel
