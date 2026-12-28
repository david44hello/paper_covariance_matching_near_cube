-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.SlopeExistObjective
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Linear

variable {n : ℕ} {f : Density n}

/-- Integrate the negative part of a projection against a fixed weight. -/
def negativeMoment (w : Density n) (v : V n) := ∫ x, max (-dot v x) 0 * w x

lemma negativeMoment_int {w : Density n} (hw : Integrable w) (ho : OnCube w) (v : V n) :
    Integrable (fun x => max (-dot v x) 0 * w x) :=
  continuous_int ((dot_cont v).neg.max continuous_const) hw ho

lemma negativeMoment_cont {w : Density n} (hw : Integrable w) (ho : OnCube w)
    (hn : 0 ≤ w) : Continuous (negativeMoment w) := by
  apply continuousOn_univ.mp
  apply ConvexOn.continuousOn isOpen_univ
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  rw [smul_eq_mul, smul_eq_mul]
  unfold negativeMoment
  have hu := (negativeMoment_int hw ho u).const_mul a
  have hv := (negativeMoment_int hw ho v).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hu hv]
  apply integral_mono (negativeMoment_int hw ho _) (hu.add hv)
  intro x
  change max (-dot (a • u + b • v) x) 0 * w x ≤
    a * (max (-dot u x) 0 * w x) + b * (max (-dot v x) 0 * w x)
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hn x)
  apply max_le
  · have hd : dot (a • u + b • v) x = a * dot u x + b * dot v x := by
      simp [dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hd]
    linarith [mul_le_mul_of_nonneg_left (le_max_left (-dot u x) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (-dot v x) 0) hb]
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

lemma negativeMoment_smul (w : Density n) (v : V n) {a : ℝ} (ha : 0 ≤ a) :
    negativeMoment w (a • v) = a * negativeMoment w v := by
  unfold negativeMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [dot_comm, dot_smul, dot_comm x, ← mul_neg, ← mul_assoc, mul_max_of_nonneg _ _ ha, mul_zero]

/-- Uniformly over unit directions, the negative moment is strictly positive
when the weight is positive near zero. -/
lemma negativeMoment_bound [NeZero n] {w : Density n} (hw : Integrable w)
    (ho : OnCube w) (hn : 0 ≤ w) (hp : ∀ᶠ x in 𝓝 (0 : V n), 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V n, c * ‖v‖ ≤ negativeMoment w v := by
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0 : V n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (negativeMoment_cont hw ho hn).continuousOn
  have hnu : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hnn (v x : V n) : 0 ≤ max (-dot v x) 0 * w x :=
    mul_nonneg (le_max_right _ _) (hn x)
  refine ⟨negativeMoment w u, ?_, ?_⟩
  · apply positive_on_half u hnu (negativeMoment_int hw ho u) (hnn u)
    filter_upwards [hp] with x hx
    intro h
    exact mul_pos (lt_max_of_lt_left (neg_pos.mpr h)) hx
  · intro v
    by_cases hv : v = 0
    · rw [hv, norm_zero, mul_zero]
      exact integral_nonneg (hnn 0)
    have hv' := norm_pos_iff.mpr hv
    have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V n) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hv'.ne']
    have hmin : negativeMoment w u ≤ negativeMoment w (‖v‖⁻¹ • v) := hm hmem
    rw [negativeMoment_smul _ _ (by positivity), inv_mul_eq_div] at hmin
    exact (le_div_iff₀ hv').mp hmin

/-- A single tangent at zero slope and level one above the starting
level gives a uniform coercivity estimate on the entire upper ray. -/
lemma objective_coercive [NeZero n] (hf : IsLaw f) (hc : OnCube f)
    (h0 : 0 < f 0) (hint : (0 : V n) ∈ interior {x | 0 < f x})
    (hi : ∀ t v, Integrable (loss f t v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, start f ≤ t → ∀ v, c * ‖v‖ ≤ objective f t v + 1 := by
  let s := start f + 1
  let w := excess f (tilt s 0)
  have hw : Integrable w := excess_int hf.integrable (rel_int (factor_cont s 0))
  have ho : OnCube w := excess_off hc (rel_off _)
  have hn : 0 ≤ w := fun x => (excess_range hf s 0 x).1
  have hp : ∀ᶠ x in 𝓝 (0 : V n), 0 < w x := by
    filter_upwards [active_near_origin hf h0 hint (show start f < s by unfold s; linarith) 0]
      with x hx
    rw [show w x = _ from excess_kernel hc s 0 x]
    exact lt_max_of_lt_left (sub_pos.mpr hx)
  obtain ⟨c,hc',hbound⟩ := negativeMoment_bound hw ho hn hp
  refine ⟨c,hc', fun t ht v => (hbound v).trans ?_⟩
  unfold objective mass
  rw [← hf.mass, ← integral_add (hi t v) hf.integrable]
  apply integral_mono (negativeMoment_int hw ho v) ((hi t v).add hf.integrable)
  intro x
  change max (-dot v x) 0 * w x ≤ penalty (f x) (kernel t v x) + f x
  rcases le_total 0 (dot v x) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h), zero_mul]
    exact add_nonneg (penalty_nonneg _ (kernel_pos _ _ _)) (hf.nonneg x)
  rw [max_eq_left (neg_nonneg.mpr h)]
  have htan := penalty_tangent (f x) (kernel_pos s 0 x) (kernel_pos t v x)
  rw [← excess_kernel hc, log_kernel_eq, log_kernel_eq, show dot (0 : V n) x = 0 by simp [dot]]
    at htan
  have hle : w x ≤ f x := (excess_range hf s 0 x).2
  have hst : s - t ≤ 1 := by unfold s; linarith
  change penalty (f x) (kernel s 0 x) - _ * w x ≤ _ at htan
  linarith [mul_le_mul_of_nonneg_right hst (hn x), penalty_nonneg (f x) (kernel_pos s 0 x)]

end Linear
end Diagonal

