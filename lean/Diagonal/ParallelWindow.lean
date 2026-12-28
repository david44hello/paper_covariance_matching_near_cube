-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelApprox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

variable {P : Prob}

lemma Uniform_interior (H : Uniform P) : ∀ᵐ x ∂M P, |x.2| < 1 := by
  let u (n : ℕ) (t : ℝ) := min 1 (max 0 (1+(n:ℝ)*(|t|-1)))
  have hc (n) : Continuous (u n) := by unfold u; fun_prop
  have hn (n t) : 0 ≤ u n t := le_min zero_le_one (le_max_left _ _)
  have hb (n t) : |u n t| ≤ 1 := by rw [abs_of_nonneg (hn _ _)]; exact min_le_left _ _
  have ht : Tendsto (fun n => ∫ t, u n t * line t) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _ : ℝ, (0:ℝ) by simp]
    apply tendsto_integral_of_dominated_convergence line
      (fun n => (test_int (hc n) 1 (hb n) line_integrable).aestronglyMeasurable) line_integrable
    · intro n
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (line_nn t)]
      exact mul_le_of_le_one_left (line_nn t) (hb _ _)
    filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with t ht ht'
    by_cases he : |t| ≤ 1
    · have h : |t| < 1 := abs_lt.mpr
        ⟨lt_of_le_of_ne (abs_le.mp he).1 ht'.symm,lt_of_le_of_ne (abs_le.mp he).2 ht⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/(1-|t|)))]
        with n h'
      have := (div_lt_iff₀ (sub_pos.mpr h)).mp h'
      simp [u,max_eq_left (show 1+(n:ℝ)*(|t|-1) ≤ 0 by linarith)]
    simp [line,he]
  let A := {x : Plane | 1 ≤ |x.2|}
  have hm : MeasurableSet A := measurableSet_le measurable_const measurable_snd.abs
  have hz : (M P).real A ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with n
    rw [← H _ (hc n) 1 (hb n),← integral_indicator_one hm]
    have hi : Integrable (fun x => u n x.2) (M P) := Integrable.of_bound
      ((hc n).comp continuous_snd).aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hb _ _)
    apply integral_mono ((integrable_const (1:ℝ)).indicator hm) hi
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hx' : 0 ≤ (n:ℝ)*(|x.2|-1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hx)
      exact le_min le_rfl (le_max_of_le_right (by linarith))
    rw [indicator_of_notMem hx]
    exact hn _ _
  have ha : M P A = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz measureReal_nonneg)).resolve_right
      (measure_ne_top _ _)
  apply ae_iff.mpr
  simpa [A] using ha

def win (P : Prob) (X : Plane → ℝ) (h t : ℝ) :=
  ∫ x, k h (x.2-t)*X x ∂M P

/-- Center the tent at (1-h)t and include the change of variables
in the normalization. The t-domain for testing stays fixed as h shrinks. -/
def response (P : Prob) (X : Plane → ℝ) (h t : ℝ) := normK h * win P X h ((1-h)*t)

lemma response_int {X : Plane → ℝ} (hc : Continuous X) (hi : Integrable X (M P))
    {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    (∫ t, f t * response P X h t ∂vol) = ∫ x, smooth f h x.2 * X x ∂M P := by
  let g := fun (t : ℝ) (x : Plane) => f t * K h x.2 t * X x
  have hu : Integrable (Function.uncurry g) (vol.prod (M P)) := by
    have hg : Continuous (Function.uncurry g) := by unfold Function.uncurry g K k; fun_prop
    have hb := (show Integrable (fun t => |f t| * normK h) vol from
      (hf.abs.mul continuous_const).continuousOn.integrableOn_Icc).mul_prod hi.abs
    refine hb.mono' hg.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖f p.1 * K h p.2.2 p.1 * X p.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (K_nn hh hh' _ _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact mul_le_of_le_one_right
      (div_nonneg (sub_nonneg.mpr hh'.le) (mul_pos (by norm_num) (mass_pos hh)).le)
      ((k_weight hh hh'.le).le _)
  have h₁ (t : ℝ) : f t * response P X h t = ∫ x, g t x ∂M P := by
    unfold response win
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold g K
    ring
  simp_rw [h₁]
  rw [integral_integral_swap hu]
  simp only [g,smooth,integral_mul_const]

lemma response_lim (H : Uniform P) {X : Plane → ℝ} (hc : Continuous X) (hi : Integrable X (M P))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun h => ∫ t, f t * response P X h t ∂vol) (𝓝[>] 0)
      (𝓝 (∫ x, f x.2*X x ∂M P)) := by
  have hs (h) (hh : 0 < h) (hh' : h < 1) : Continuous (smooth f h) := by
    unfold smooth
    apply continuous_of_dominated (bound := fun t => |f t| * normK h)
      (fun y => (show Continuous (fun t => f t * K h y t) by unfold K k; fun_prop).aestronglyMeasurable)
      _ (hf.abs.mul continuous_const).continuousOn.integrableOn_Icc
    · filter_upwards with t
      unfold K k
      fun_prop
    intro y
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (K_nn hh hh' _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (div_nonneg (sub_nonneg.mpr hh'.le) (mul_pos (by norm_num) (mass_pos hh)).le)
      ((k_weight hh hh'.le).le _)) (abs_nonneg _)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 := by
    exact Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := J))
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by constructor <;> norm_num))
  have ht : Tendsto (fun h => ∫ x, smooth f h x.2 * X x ∂M P) (𝓝[>] 0)
      (𝓝 (∫ x, f x.2 * X x ∂M P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B*|X x|)
      (he.mono fun h hh => (((hs h hh.1 hh.2).comp continuous_snd).mul hc).aestronglyMeasurable)
      ?_ (hi.abs.const_mul _) ?_
    · filter_upwards [he] with h hh
      filter_upwards with x
      change ‖smooth f h x.2 * X x‖ ≤ B*|X x|
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (smooth_bound hf hb hB hh.1 hh.2 _) (abs_nonneg _)
    exact (Uniform_interior H).mono (fun x hx => (smooth_lim hf hx).mul_const (X x))
  exact ht.congr' (he.mono fun h hh => (response_int hc hi hf hh.1 hh.2).symm)

end Direct
end Diagonal.Parallel
