-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PredictionMatrix
public import Diagonal.OmittedLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Diagonal.Prediction
open LogConcaveEntropy278 (densityMeasure)
variable {n : ℕ} {f : Density n} {q : ℝ}

/-- Integrable subdensity of the cube with positive mass `q`. No convexity assumption. -/
structure Deletion (f : Density n) (q : ℝ) : Prop where
  pos : 0 < q
  nn : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ cube n x
  int : Integrable f
  mass : (∫ x, f x) = q

def removed (f : Density n) (q : ℝ) := fun x => f x / q
def probability (f : Density n) (q : ℝ) := densityMeasure volume (removed f q)

namespace Deletion
variable (h : Deletion f q)
include h

theorem off : OnCube f := by
  intro x hx
  exact le_antisymm ((h.le x).trans_eq (cube_off_Q x hx)) (h.nn x)

theorem nonneg (x : V n) : 0 ≤ removed f q x := div_nonneg (h.nn x) h.pos.le

theorem normalized : Integrable (removed f q) := h.int.div_const _

theorem prob : IsProbabilityMeasure (probability f q) := by
  constructor
  rw [probability,densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.normalized (ae_of_all _ h.nonneg),
    show (∫ x, removed f q x) = 1 by
      unfold removed
      rw [integral_div,h.mass,div_self h.pos.ne'],ENNReal.ofReal_one]

theorem support : ∀ᵐ x ∂probability f q, x ∈ Q n := by
  rw [ae_iff]
  have hh : {x | ¬x ∈ Q n} = (Q n)ᶜ := rfl
  rw [hh,probability,densityMeasure,withDensity_apply _ (Q_body n).1.measurableSet.compl]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem (Q_body n).1.measurableSet.compl] with x hx
  simp [removed,h.off x hx]

theorem eval (F : Density n) :
    (∫ x, F x ∂probability f q) = (∫ x, F x * f x) / q := by
  rw [probability,densityMeasure,integral_withDensity_eq_integral_toReal_smul₀
    h.normalized.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (h.nonneg x),smul_eq_mul,removed]
  ring

theorem budget : Budget (probability f q) (Real.log (1/q)) := by
  let := h.prob
  refine ⟨h.prob,h.support,?_⟩
  intro F hc he
  let L := Real.log (1/q)
  have hq := h.pos
  have hl : Real.exp L = 1/q := Real.exp_log (by positivity)
  have hi := Linear.continuous_int hc h.int h.off
  have hh : Integrable (fun x => F x * f x - L * f x + f x) :=
    (hi.sub (h.int.const_mul _)).add h.int
  have hb := integral_mono hh ((Transition.Tilt.cube_int hc.rexp).const_mul q) (by
    intro x
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (F x-L)) (h.nn x)
    rw [Real.exp_sub,hl,one_div,div_inv_eq_mul] at hx
    dsimp only
    linarith only [hx,mul_le_mul_of_nonneg_left (h.le x) (mul_nonneg hq.le (Real.exp_nonneg (F x)))])
  have hj : Integrable (fun x => F x * f x - L * f x) := hi.sub (h.int.const_mul _)
  rw [integral_add hj h.int,integral_sub hi (h.int.const_mul _),
    integral_const_mul,integral_const_mul,h.mass] at hb
  rw [h.eval,div_le_iff₀ h.pos]
  change _ ≤ L*q
  linarith only [hb,mul_le_of_le_one_right hq.le he]

end Deletion

def massScore (f : Density n) : Sq n :=
  Matrix.of fun i j => ∫ x, Transition.testEntry i j x * f x

theorem Deletion.matrix (h : Deletion f q) :
    ∃ M : Sq n, M.PosSemidef ∧ M.trace ≤ 2 * Real.log (1/q) ∧ (∀ i, M i i ≤ 3) ∧
      ‖massScore f - q • M‖ ≤ q * Real.sqrt (120 * Real.log (1/q)) := by
  obtain ⟨M,hM,ht,hi,he⟩ := h.budget.matrix
  refine ⟨M,hM,ht,hi,?_⟩
  have hscore : massScore f = q • score (probability f q) := by
    ext i j
    rw [massScore,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,score,Matrix.of_apply,h.eval,
      mul_div_cancel₀ _ h.pos.ne']
    rfl
  rw [hscore,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h.pos]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le he) h.pos.le

theorem Deletion.norm (h : Deletion f q) :
    ‖massScore f‖ ≤ q * (2 * Real.log (1/q) + Real.sqrt (120 * Real.log (1/q))) := by
  obtain ⟨M,hM,ht,_,he⟩ := h.matrix
  have hh : ‖q • M‖ ≤ q * (2 * Real.log (1/q)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_left ((Envelope.frob_le_trace hM).trans ht) h.pos.le
  linarith only [norm_sub_norm_le (massScore f) (q • M),he,hh]

end Diagonal.Prediction
