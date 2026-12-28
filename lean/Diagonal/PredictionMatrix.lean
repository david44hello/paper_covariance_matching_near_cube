-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PredictionBudget

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Diagonal.Prediction
variable {n : ℕ} {μ : Measure (V n)} {L : ℝ}

def penalty (a x : ℝ) := a * (3 * (x*x) - 1) - (2*a)^2/2

theorem penalty_mgf (a : ℝ) :
    (∫ y, Real.exp (penalty a y) * Linear.box y) ≤ 1 := by
  have he (y) : Real.exp (penalty a y) * Linear.box y =
      Real.exp (a * (3 * (y*y) - 1)) * Linear.box y / Real.exp ((2*a)^2/2) := by
    rw [penalty,Real.exp_sub,div_mul_eq_mul_div]
  simp_rw [he]
  rw [integral_div,div_le_one (Real.exp_pos _)]
  exact Match.QuadraticMGF.box_diag a

theorem penalty_product (a : V n) :
    (∫ x : V n, Real.exp (∑ i, penalty (a i) (x i)) * cube n x) ≤ 1 := by
  simp_rw [Real.exp_sum]
  rw [Linear.box_eq (fun i t => Real.exp (penalty (a i) t))]
  refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x =>
    mul_nonneg (Real.exp_nonneg _) (Transition.Tilt.box_nn _)) (fun i _ => penalty_mgf (a i))).trans ?_
  simp

theorem Budget.diagonal (h : Budget μ L) : ∑ i, deviation h.X i ^ 2 ≤ 8*L := by
  let := h.prob
  let a := fun i => deviation h.X i / 4
  have hc (i) : Continuous (fun x : V n => penalty (a i) (x i)) := by unfold penalty; fun_prop
  have he := h.exp (fun x => ∑ i, penalty (a i) (x i))
    (continuous_finsetSum _ (fun i _ => hc i)) (penalty_product a)
  have hi (i : Fin n) : (∫ x, penalty (a i) (x i) ∂μ) = deviation h.X i ^ 2 / 8 := by
    have h1 := h.integrable (F := fun x => x i*x i) (by fun_prop)
    have h2 : Integrable (fun x : V n => 3*(x i*x i) - 1) μ :=
      (h1.const_mul 3).sub (integrable_const _)
    simp only [penalty]
    rw [integral_sub (h2.const_mul _) (integrable_const _),integral_const_mul,
      integral_sub (h1.const_mul _) (integrable_const _),integral_const_mul,
      eval_inner (h.coords i) (h.coords i),real_inner_self_eq_norm_sq]
    simp only [integral_const,probReal_univ,one_smul,a,deviation]
    ring
  rw [integral_finsetSum _ (fun i _ => h.integrable (hc i))] at he
  simp only [hi,← Finset.sum_div] at he
  linarith only [he]

def score (μ : Measure (V n)) : Sq n :=
  Matrix.of fun i j => ∫ x, (3 * (x i * x j) - (1:Sq n) i j) ∂μ

theorem Budget.score_eq (h : Budget μ L) : score μ = (3:ℝ) • gram ℝ h.X - 1 := by
  let := h.prob
  ext i j
  have hi := h.integrable (F := fun x => x i * x j) (by fun_prop)
  rw [score,Matrix.of_apply,integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    eval_inner (h.coords i) (h.coords j),integral_const,probReal_univ,one_smul]
  rfl

/-- A trace approximation for a dominated probability on a cube.
No eigenvalue truncation or hypothesis on the dimension is used. -/
theorem Budget.matrix (h : Budget μ L) :
    ∃ M : Sq n, M.PosSemidef ∧ M.trace ≤ 2*L ∧ (∀ i, M i i ≤ 3) ∧
      ‖score μ - M‖^2 ≤ 120 * L := by
  obtain ⟨a,ha⟩ := choose_coeff h.X
  rw [h.score_eq]
  exact gram_approx ha h.unit (h.prediction_cost ha) h.diagonal

end Diagonal.Prediction
