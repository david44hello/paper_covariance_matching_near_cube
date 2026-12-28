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

/-! Convexity in the level and slope jointly. The integrands have a
supporting affine function at every log-kernel value, including ties. -/

lemma penalty_tangent {p q : ℝ} (b : ℝ) (hp : 0 < p) (hq : 0 < q) :
    penalty b p - (Real.log q - Real.log p) * max (b-p) 0 ≤ penalty b q := by
  rcases lt_or_ge p b with hb|hb
  · have hb' := hp.trans hb
    rw [penalty, ite_eq_left hb, max_eq_left (sub_nonneg.mpr hb.le)]
    rcases lt_or_ge q b with h|h
    · rw [penalty, ite_eq_left h]
      linarith [penalty_nn hp hq]
    · rw [penalty, ite_eq_right (not_lt.mpr h)]
      linarith [penalty_nn hp hb',
        mul_le_mul_of_nonneg_right (Real.log_le_log hb' h) (sub_nonneg.mpr hb.le)]
  · rw [penalty, ite_eq_right (not_lt.mpr hb), max_eq_right (sub_nonpos.mpr hb),
      mul_zero, sub_zero]
    exact penalty_nonneg _ hq

lemma convex_penalty {p q r : ℝ} (c : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : Real.log r = a * Real.log p + b * Real.log q) :
    penalty c r ≤ a * penalty c p + b * penalty c q := by
  have h₁ := mul_le_mul_of_nonneg_left (penalty_tangent c hr hp) ha
  have h₂ := mul_le_mul_of_nonneg_left (penalty_tangent c hr hq) hb
  rw [show b = 1-a by linarith] at he h₂ ⊢
  rw [he] at h₁ h₂
  linarith

lemma objective_convex (hi : ∀ t v, Integrable (loss f t v)) :
    ConvexOn ℝ univ (fun p : ℝ × V n => objective f p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨s,u⟩ - ⟨t,v⟩ - a b ha hb hab
  change objective f (a * s + b * t) (a • u + b • v) ≤
    a * objective f s u + b * objective f t v
  unfold objective mass
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi s u).const_mul a) ((hi t v).const_mul b)]
  apply integral_mono (hi _ _) (((hi s u).const_mul a).add ((hi t v).const_mul b))
  intro x
  apply convex_penalty (f x) (kernel_pos s u x) (kernel_pos t v x)
    (kernel_pos _ _ x) ha hb hab
  rw [log_kernel_eq, log_kernel_eq, log_kernel_eq]
  have hd : dot (a • u + b • v) x = a * dot u x + b * dot v x := by
    simp [dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hd, show b = 1-a by linarith]
  ring

lemma objective_continuous (hi : ∀ t v, Integrable (loss f t v)) :
    Continuous (fun p : ℝ × V n => objective f p.1 p.2) := by
  simpa only [interior_univ, continuousOn_univ] using
    (objective_convex hi).continuousOn_interior

end Linear
end Diagonal

