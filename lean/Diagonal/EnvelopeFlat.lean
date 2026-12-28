-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeUpper
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {b : ℝ}

/-- With equal weights and scalar symmetric part, W = 0 attains the
supremum. The value follows by independence of the coordinates. -/
theorem equal_payoff (k : ℕ) :
    payoff b (fun _ : Fin k => (k : ℝ)⁻¹) ((k : ℝ)⁻¹ • (1 : Sq k)) =
      Phi (b / ((k : ℝ) * Real.sqrt k)) ^ k := by
  let c := b / ((k : ℝ) * Real.sqrt k) / (2 * Real.sqrt 3)
  let f := fun x : ℝ => Real.exp (-c * |x|)
  have he (x : V k) :
      kernel16 b (fun _ : Fin k => (k : ℝ)⁻¹)
        (((k : ℝ)⁻¹ • (1 : Sq k)) *ᵥ x) = ∏ i, f (x i) := by
    unfold kernel16 f
    rw [← Real.exp_sum, Finset.mul_sum, smul_mulVec, one_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast,
      Real.sqrt_inv, c]
    ring
  unfold payoff
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow f, Fintype.card_fin]
  rfl

theorem equal_value (hb : 0 ≤ b) (k : ℕ) (hk : 0 < k) :
    F b (equalModel k hk).p (equalModel k hk).C =
      Phi (b / ((k : ℝ) * Real.sqrt k)) ^ k := by
  refine le_antisymm (ciSup_le fun W => flat_payoff hk hb W) ?_
  rw [← equal_payoff k]
  exact unrotated_le_F hb _ _

theorem singleton_value (hb : 0 ≤ b) :
    F b (equalModel 1 one_pos).p (equalModel 1 one_pos).C = Phi b := by
  simpa using equal_value hb 1 one_pos

end Envelope
end Diagonal

