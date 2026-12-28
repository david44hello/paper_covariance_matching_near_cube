-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearMin
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! From a continuous minimizing slope and a supporting slope to the
continuity hypotheses in the active-constraint argument. -/

variable {f : Density n} {t : ℝ} {v : V n} {Vt : ℝ → V n}

lemma loss_int (hf : IsLaw f) (hc : OnCube f)
    (h : ∀ x, f x ≤ kernel (start f) v x) (s : ℝ) (u : V n) :
    Integrable (loss f s u) := by
  let g := fun x => |Real.log (kernel (start f) v x) - Real.log (kernel s u x)|
  have hh (a : ℝ) (w : V n) : Continuous (fun x => Real.log (kernel a w x)) :=
    (kernel_cont a w).log (fun x => (kernel_pos _ _ _).ne')
  have hg : Continuous g := ((hh _ _).sub (hh _ _)).abs
  have hm : Measurable (loss f s u) := by
    have h1 := hf.upper.measurable
    have h2 := (kernel_cont s u).measurable
    exact Measurable.ite (measurableSet_lt h2 h1)
      (((h1.mul (h1.log.sub h2.log)).sub h1).add h2) measurable_const
  refine (continuous_int hg hf.integrable hc).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, loss, abs_of_nonneg (penalty_nonneg _ (kernel_pos _ _ _))]
  unfold penalty
  split
  · rename_i hx
    have h0 := (kernel_pos s u x).trans hx
    have h1 : Real.log (f x) - Real.log (kernel s u x) ≤ g x :=
      (sub_le_sub_right (Real.log_le_log h0 (h x)) _).trans (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right h1 h0.le]
  · exact mul_nonneg (abs_nonneg _) (hf.nonneg _)

lemma tilt_tendsto (hv : ContinuousOn Vt (Ioi (start f))) (ht : start f < t)
    (x : V n) : Tendsto (fun s => tilt s (Vt s) x)
      (𝓝[Ioi (start f)] t) (𝓝 (tilt t (Vt t) x)) := by
  let l := 𝓝[Ioi (start f)] t
  have h := (hv t ht).tendsto
  have hh : Tendsto (fun s => dot (Vt s) x) l (𝓝 (dot (Vt t) x)) := by
    have hc : Continuous (fun w : V n => dot w x) := by unfold dot; fun_prop
    exact (hc.tendsto _).comp h
  have h0 : Tendsto (fun s => s) l (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (h0.neg.add hh).rexp.mul tendsto_const_nhds

lemma cont_mass (hf : IsLaw f) (hv : ContinuousOn Vt (Ioi (start f))) :
    ContinuousOn (fun s => mass (excess f (tilt s (Vt s)))) (Ioi (start f)) := by
  intro t ht
  have h1 : ∀ᵐ x ∂volume, Tendsto (fun s => excess f (tilt s (Vt s)) x)
      (𝓝[Ioi (start f)] t) (𝓝 (excess f (tilt t (Vt t)) x)) := by
    filter_upwards with x
    exact (tendsto_const_nhds.sub (tilt_tendsto hv ht x)).max tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence f
    (Eventually.of_forall fun s =>
      (excess_int hf.integrable (rel_int (factor_cont s (Vt s)))).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (excess_range hf s (Vt s) x).1]
      exact (excess_range hf s (Vt s) x).2) hf.integrable h1

lemma cont_inactive (hf : IsLaw f) (hv : ContinuousOn Vt (Ioi (start f)))
    (hm : ∀ t, start f < t → ∀ᵐ x ∂volume, x ∈ Q n → f x ≠ tilt t (Vt t) x) :
    ContinuousOn (fun s => inactive f (tilt s (Vt s))) (Ioi (start f)) := by
  intro t ht
  let g := fun s => {x | f x ≤ tilt s (Vt s) x}.indicator (cube n)
  have hi (s : ℝ) : Integrable (g s) :=
    (cube_isLaw n).integrable.indicator (measurableSet_le hf.upper.measurable (tilt_meas _ _))
  have h1 : ∀ᵐ x ∂volume, Tendsto (fun s => g s x) (𝓝[Ioi (start f)] t) (𝓝 (g t x)) := by
    filter_upwards [hm t ht] with x hx
    refine tendsto_const_nhds.congr' ?_
    by_cases h : x ∈ Q n
    · rcases lt_or_gt_of_ne (hx h) with hlt|hgt
      · filter_upwards [(tilt_tendsto hv ht x).eventually (lt_mem_nhds hlt)] with s hs
        simp [g, hlt.le, hs.le]
      · filter_upwards [(tilt_tendsto hv ht x).eventually (gt_mem_nhds hgt)] with s hs
        simp [g, not_le.mpr hgt, not_le.mpr hs]
    · exact Eventually.of_forall fun s => by simp [g, indicator, cube_off n x h]
  exact tendsto_integral_filter_of_dominated_convergence (cube n)
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => by
      have hc := (cube_isLaw n).nonneg x
      simp only [indicator, Real.norm_eq_abs]
      split <;> simp [abs_of_nonneg hc, hc])
    (cube_isLaw n).integrable h1

structure SlopePath (f : Density n) (Vt : ℝ → V n) : Prop where
  supporting : ∃ v, ∀ x, f x ≤ kernel (start f) v x
  continuous : ContinuousOn Vt (Ioi (start f))
  minimum : ∀ t, start f < t → ∀ v, objective f t (Vt t) ≤ objective f t v
  contact : ∀ t, start f < t → ∀ᵐ x ∂volume, x ∈ Q n → f x ≠ tilt t (Vt t) x

def SlopeExistence : Prop := ∀ {n : ℕ} [NeZero n] {f : Density n}, IsLaw f → OnCube f →
  0 < f 0 → L1 (fun x => f x - cube n x) ≤ 1/4 → ∃ Vt, SlopePath f Vt

lemma minimization_of_path (h : SlopeExistence) : Minimization := by
  intro n hn f hf hc h0 hl
  obtain ⟨Vt,hv⟩ := h hf hc h0 hl
  obtain ⟨v,hv'⟩ := hv.supporting
  exact ⟨Vt, loss_int hf hc hv', hv.supporting, hv.minimum, cont_mass hf hv.continuous,
    cont_inactive hf hv.continuous hv.contact⟩

end Linear
end Diagonal
