-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.SlopeExistSupport
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Linear

variable {n : ℕ} {f : Density n}

/-! Strictness of the stationarity equation. This gives uniqueness
without differentiating the objective a second time. -/

lemma minimizer_unique (hf : IsLaw f) (hc : OnCube f)
    (h0 : 0 < f 0) (hint : (0 : V n) ∈ interior {x | 0 < f x})
    {t : ℝ} (ht : start f < t) (hi : ∀ v, Integrable (loss f t v))
    {u v : V n} (hu : ∀ w, objective f t u ≤ objective f t w)
    (hv : ∀ w, objective f t v ≤ objective f t w) : u = v := by
  by_contra hne
  let d := u - v
  let w := fun z => excess f (tilt t z)
  let g := fun x => dot d x * w v x - dot d x * w u x
  have hw (z : V n) : Integrable (w z) :=
    excess_int hf.integrable (rel_int (factor_cont t z))
  have ho (z : V n) : OnCube (w z) := excess_off hc (rel_off _)
  have hdi (z : V n) := dot_int (hw z) (ho z) d
  have hzero : (∫ x, g x) = 0 := by
    unfold g
    rw [integral_sub (hdi v) (hdi u), ← proj_eq (hw v) (ho v), ← proj_eq (hw u) (ho u)]
    have hv' : mean (w v) = 0 := objective_center hf hc hi hv
    have hu' : mean (w u) = 0 := objective_center hf hc hi hu
    rw [proj, proj, hv', hu', sub_self]
  have he (x : V n) :
      dot d x = Real.log (kernel t u x) - Real.log (kernel t v x) := by
    rw [log_kernel_eq, log_kernel_eq, dot_comm, dot_sub, dot_comm x u, dot_comm x v]
    ring
  have hnn (x : V n) : 0 ≤ g x := by
    unfold g w
    rw [← mul_sub, excess_kernel hc, excess_kernel hc, he]
    rcases le_total (kernel t u x) (kernel t v x) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.log_le_log (kernel_pos _ _ _) h))
        (sub_nonpos.mpr (max_le_max (sub_le_sub_left h _) le_rfl))
    · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log (kernel_pos _ _ _) h))
        (sub_nonneg.mpr (max_le_max (sub_le_sub_left h _) le_rfl))
  apply hzero.not_gt
  apply positive_on_half (g := g) d (sub_ne_zero.mpr hne) ((hdi v).sub (hdi u)) hnn
  filter_upwards [active_near_origin hf h0 hint ht u, active_near_origin hf h0 hint ht v]
    with x hu' hv'
  intro hx
  have hlt : kernel t u x < kernel t v x := by
    rw [he] at hx
    exact (Real.log_lt_log_iff (kernel_pos _ _ _) (kernel_pos _ _ _)).mp (sub_neg.mp hx)
  unfold g w
  rw [← mul_sub, excess_kernel hc, excess_kernel hc,
    max_eq_left (sub_nonneg.mpr hv'.le), max_eq_left (sub_nonneg.mpr hu'.le)]
  exact mul_pos_of_neg_of_neg hx (by linarith)

end Linear
end Diagonal

