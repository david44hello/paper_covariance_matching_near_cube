-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Affinity
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

/-! A bounded surrogate for exp, concave in exp. Its tangent at a
partial sum separates the coordinate being replaced. -/
def cap (K x : ℝ) := K * Real.exp x / (K + Real.exp x)
def weight (K x : ℝ) := cap K x * (1 - cap K x / K)
def Test (K : ℝ) (h : ℝ → ℝ) : Prop :=
  Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ K) ∧
    ∀ x y, |h x - h y| ≤ K * |x - y|

variable {K : ℝ} (hK : 0 < K)
include hK

theorem cap_bound (x : ℝ) : 0 ≤ cap K x ∧ cap K x ≤ K ∧ cap K x ≤ Real.exp x := by
  unfold cap
  refine ⟨by positivity, ?_, ?_⟩ <;> rw [div_le_iff₀ (by positivity)] <;>
    nlinarith [Real.exp_pos x]

theorem cap_mono {x y : ℝ} (h : x ≤ y) : cap K x ≤ cap K y := by
  unfold cap
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (sq_nonneg K)]

theorem cap_test : Test K (cap K) := by
  have h1 (x y : ℝ) (h : y ≤ x) : cap K x - cap K y ≤ K * |x-y| := by
    have h2 : cap K x * Real.exp (y-x) ≤ cap K y := by
      unfold cap
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, add_sub_cancel,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (cap_bound hK x).1
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h2,h3,mul_le_mul_of_nonneg_right (cap_bound hK x).2.1 (sub_nonneg.mpr h)]
  refine ⟨by unfold cap; fun_prop (disch := intro x; positivity),
    fun x => ⟨(cap_bound hK x).1,(cap_bound hK x).2.1⟩, ?_⟩
  intro x y
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (cap_mono hK h))]
    exact h1 x y h
  rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (cap_mono hK h))]
  exact h1 y x h

theorem weight_bound (x : ℝ) : 0 ≤ weight K x ∧ weight K x ≤ cap K x := by
  have h := (cap_test hK).2.1 x
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr ((div_le_one hK).mpr h.2)),
    mul_le_of_le_one_right h.1 (sub_le_self _ (div_nonneg h.1 hK.le))⟩

theorem weight_test : Test K (weight K) := by
  have h := cap_test hK
  have hc := h.1
  refine ⟨hc.mul (continuous_const.sub (hc.div_const K)),
    fun x => ⟨(weight_bound hK x).1, (weight_bound hK x).2.trans (h.2.1 x).2⟩, ?_⟩
  intro x y
  have he : weight K x - weight K y =
      (cap K x - cap K y) * (1 - (cap K x + cap K y)/K) := by unfold weight; ring
  rw [he,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (h.2.2 x y)
  rw [abs_le]
  constructor
  · have hu : (cap K x + cap K y)/K ≤ 2 := (div_le_iff₀ hK).mpr
      (by linarith [(h.2.1 x).2,(h.2.1 y).2])
    linarith
  exact sub_le_self _ (div_nonneg (add_nonneg (h.2.1 x).1 (h.2.1 y).1) hK.le)

theorem cap_step (x t : ℝ) :
    cap K (x+t) ≤ cap K x + (Real.exp t - 1) * weight K x := by
  unfold weight cap
  rw [Real.exp_add]
  field_simp
  linarith only [mul_nonneg (mul_nonneg hK.le (Real.exp_nonneg x))
    (sq_nonneg (Real.exp t - 1))]

end Diagonal.Paths
