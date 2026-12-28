-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.GaussianRows
public import Diagonal.EnvelopeGrowth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

open Matrix
namespace GaussianRows

variable {b : ℝ}

def rowComparison (b : ℝ) : Prop :=
  ∀ {k : ℕ} (a : Fin k), SingleRowBound (b / (2 * Real.sqrt 3)) a

/-- Apply the weighted version of the Gaussian comparison to all finite
block models. The weights are the square roots of the block proportions. -/
theorem initial_payoff (hb : 0 ≤ b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3))) (hrow : rowComparison b)
    (M : GaussianModel) : Phi b ≤ payoff b M.p M.C := by
  obtain ⟨U, w, hU, hU', he, hw, hs⟩ := Envelope.psd_eigenbasis M.psd
  let u (j : Fin M.k) (i : Fin M.k) := U i j
  have hu (j : Fin M.k) : ∑ i, u j i ^ 2 = 1 := by
    have h := congrArg (fun A : Sq M.k => A j j) hU'
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      u, pow_two] using h
  have hR := laplace_ge_Phi M.hk hb hm hrow (fun i => (M.positive i).le)
    M.total hw (hs.trans M.tr).le hu
  let h (x : V M.k) := kernel16 b M.p (M.C *ᵥ x)
  have hc : Continuous h :=
    (Envelope.kernel_continuous b M.p).comp (Envelope.mulVec_cont M.C)
  have heq (x : V M.k) :
      Real.exp (-(b / (2 * Real.sqrt 3)) * R M.p w u x) = h (U *ᵥ x) := by
    unfold h kernel16 R
    rw [mulVec_mulVec, he]
    simp only [mulVec, dotProduct, mul_diagonal, u, mul_comm (w _)]
  refine hR.trans_eq ?_
  calc
    _ = ∫ x, h x ∂(normalVec M.k).map U.mulVec := by
      rw [integral_map (Envelope.mulVec_cont U).measurable.aemeasurable hc.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall heq)
    _ = _ := by rw [Envelope.normal_rotate U hU]; rfl

/-- In the initial parameter range the Gaussian envelope is exactly the
one-dimensional value, given the weighted single-row estimate. -/
theorem envelope_eq (hb : 0 ≤ b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3))) (hrow : rowComparison b) :
    Psi b = Phi b := by
  apply le_antisymm (Envelope.Psi_le_Phi hb)
  exact le_ciInf fun M => (initial_payoff hb hm hrow M).trans (Envelope.unrotated_le_F hb _ _)

end GaussianRows
end Diagonal
