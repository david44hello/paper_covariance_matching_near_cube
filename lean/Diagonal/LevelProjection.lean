-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BoundedProjection
public import Diagonal.Linear

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Linear
open OneDim.Projection
variable {n : ℕ} {f : Density n}

/-- Restriction of a cube density to a convex moving region. -/
theorem level_projection {S : Set (ℝ × V n)} (hs : MeasurableSet S)
    (hcv : Convex ℝ S) (hf : BoxFunction f) :
    let F := fun r => ∫ x, (S.indicator (fun z => f z.2)) (r,x)
    ConcaveOn ℝ {r | 0 < F r} (fun r => Real.log (F r)) := by
  let F := S.indicator (fun z => f z.2)
  have hsupp (x : ℝ × V n) : 0 < F x ↔ x ∈ S ∧ 0 < f x.2 := by
    by_cases hx : x ∈ S <;> simp [F,hx]
  have ho (r : ℝ) : OnCube (fun x => F (r,x)) := by
    intro x hx
    simp [F,indicator,hf.off x hx]
  obtain ⟨C,hC⟩ := hf.bound
  have hb : ∃ D, ∀ x, F x ≤ D := by
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : x ∈ S
    · rw [show F x = f x.2 from indicator_of_mem hx _]
      exact (hC _).trans (le_max_left _ _)
    rw [show F x = 0 from indicator_of_notMem hx _]
    exact le_max_right _ _
  apply BoxProjection.marginal (F := F) ((hf.meas.comp measurable_snd).indicator hs)
    (fun _ => indicator_nonneg (fun _ _ => hf.nn _) _) ho hb
  refine ⟨?_,?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx,hx'⟩ := (hsupp x).mp hx
    obtain ⟨hy,hy'⟩ := (hsupp y).mp hy
    exact (hsupp _).mpr ⟨hcv hx hy ha hb hab,hf.lc.1 hx' hy' ha hb hab⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx,hx'⟩ := (hsupp x).mp hx
    obtain ⟨hy,hy'⟩ := (hsupp y).mp hy
    simp only [F,indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem (hcv hx hy ha hb hab)]
    exact hf.lc.2 hx' hy' ha hb hab

theorem halfspace_midpoint : HalfspaceMidpoint := by
  intro n f hf ho u a b
  let S : Set (ℝ × V n) := {p | p.1 < dot u p.2}
  have hs : MeasurableSet S :=
    measurableSet_lt measurable_fst ((dot_cont u).measurable.comp measurable_snd)
  have hc : Convex ℝ S := by
    rintro ⟨s,x⟩ hx ⟨t,y⟩ hy c d h1 h2 h
    change s < dot u x at hx
    change t < dot u y at hy
    change c*s+d*t < dot u (c • x + d • y)
    rw [show dot u (c • x + d • y) = c * dot u x + d * dot u y by
      simp [dot,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]]
    rcases h1.eq_or_lt with h0 | h0
    · subst c; simp only [zero_add] at h; subst d; simpa using hy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h0)
      (mul_le_mul_of_nonneg_left hy.le h2)
  have h := level_projection hs hc (box_of_law hf ho)
  have he (r : ℝ) : (∫ x, S.indicator (fun z => f z.2) (r,x)) = survival f u r := by
    unfold survival mass
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : r < dot u x <;> simp [indicator,S,half,hx]
  dsimp only at h
  simp_rw [he] at h
  rcases (half_nn hf u a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul]; exact sq_nonneg _
  rcases (half_nn hf u b).eq_or_lt with hb | hb
  · rw [← hb, mul_zero]; exact sq_nonneg _
  have h1 := h.1 ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have h2 := h.2 ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have heq : (1/2:ℝ) • a + (1/2:ℝ) • b = (a+b)/2 := by simp only [smul_eq_mul]; ring
  rw [heq] at h1
  change 0 < survival f u ((a+b)/2) at h1
  dsimp only at h2
  rw [heq] at h2
  apply (Real.log_le_log_iff (mul_pos ha hb) (pow_pos h1 2)).mp
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow]
  simp only [smul_eq_mul] at h2
  push_cast
  linarith only [h2]

theorem tilt_function (t : ℝ) (v : V n) : BoxFunction (tilt t v) := by
  have h (x : V n) : 0 < tilt t v x ↔ x ∈ Q n := by
    by_cases hx : x ∈ Q n
    · exact iff_of_true (by rw [tilt_box t v hx]; exact kernel_pos _ _ _) hx
    · simp [tilt_eq,hx]
  refine ⟨fun _ => tilt_nonneg t v _,fun x hx => by simp [tilt_eq,hx],tilt_meas t v,?_,?_⟩
  · obtain ⟨C,hC⟩ := (Q_body n).1.exists_bound_of_continuousOn (kernel_cont t v).continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : x ∈ Q n
    · rw [tilt_box t v hx]
      exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
    simp [tilt_eq,hx]
  · have he : {x | 0 < tilt t v x} = Q n := Set.ext h
    rw [he]
    refine ⟨(Q_body n).2.1,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [tilt_box t v hx,tilt_box t v hy,tilt_box t v ((Q_body n).2.1 hx hy ha hb hab),
      kernel_affine t v x y hab,smul_eq_mul,le_refl]

theorem tail_log_concave : Prekopa := by
  intro n f hf ho t v
  let S : Set (ℝ × V n) := {p | Real.exp p.1 * tilt t v p.2 < f p.2}
  have hs : MeasurableSet S := measurableSet_lt
    (measurable_fst.exp.mul ((tilt_meas _ _).comp measurable_snd)) (hf.upper.measurable.comp measurable_snd)
  have h (r : ℝ) (x : V n) : (r,x) ∈ S ↔
      0 < f x ∧ r + Real.log (kernel t v x) < Real.log (f x) := by
    have h0 := kernel_pos t v x
    change Real.exp r * tilt t v x < f x ↔ _
    by_cases hx : x ∈ Q n
    · rw [tilt_box t v hx]
      have hv := mul_pos (Real.exp_pos r) h0
      constructor
      · intro ha
        have hl := Real.log_lt_log hv ha
        rw [Real.log_mul (Real.exp_pos _).ne' h0.ne',Real.log_exp] at hl
        exact ⟨hv.trans ha,hl⟩
      · rintro ⟨hf',hl⟩
        apply (Real.log_lt_log_iff hv hf').mp
        rwa [Real.log_mul (Real.exp_pos _).ne' h0.ne',Real.log_exp]
    rw [ho x hx,tilt_eq,indicator_of_notMem hx,mul_zero]
    simp
  have hc : Convex ℝ S := by
    rintro ⟨r,x⟩ hx ⟨s,y⟩ hy a b ha hb hab
    obtain ⟨hx,hx'⟩ := (h r x).mp hx
    obtain ⟨hy,hy'⟩ := (h s y).mp hy
    apply (h _ _).mpr
    refine ⟨hf.concave.1 hx hy ha hb hab,?_⟩
    have hl := hf.concave.2 hx hy ha hb hab
    change a*r+b*s + Real.log (kernel t v (a • x + b • y)) < Real.log (f (a • x + b • y))
    rw [kernel_affine _ _ _ _ hab]
    simp only [smul_eq_mul] at hl
    rcases ha.eq_or_lt with h0 | h0
    · subst a; simp only [zero_add] at hab; subst b; simpa using hy'
    linarith only [hl,mul_lt_mul_of_pos_left hx' h0, mul_le_mul_of_nonneg_left hy'.le hb]
  have he (r : ℝ) : (∫ x, S.indicator (fun z => tilt t v z.2) (r,x)) =
      tail f (tilt t v) (Real.exp r) := by
    unfold tail mass
    exact integral_congr_ae (ae_of_all _ fun x => by simp [S,indicator])
  have ht := level_projection hs hc (tilt_function t v)
  dsimp only at ht
  simp_rw [he] at ht
  exact ht

end Linear
end Diagonal
