-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ZeroRowRealize

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Transition
open Envelope

/-- The actual PSD predictions supply the hypothesis in every
sufficiently large dimension. One may subsequently use any family D
satisfying the same estimates. -/
theorem ZeroRow.approximation_exists {f : Family} {A : Basis}
    (hf : Regime f 0) (ha : Near f A) : ∃ D : ∀ n, Sq n, ZeroRow.Approximation f A D := by
  classical
  obtain ⟨hq,hl⟩ := near_law hf ha
  let Q (n : ℕ) (D : Sq n) :=
    D.PosSemidef ∧ D.trace ≤ 1 ∧
    (∀ i, 2 * Real.log (1 / eta (reframe f A) n) * D i i ≤ 3) ∧
    ‖(3:ℝ) • cov (reframe f A n) - 1 + (2 * entropyScale (eta (reframe f A) n)) • D‖ ≤
      entropyScale (eta (reframe f A) n) * Prediction.error (eta (reframe f A) n)
  have h : ∀ᶠ n in atTop, ∃ D, Q n D := by
    filter_upwards [hf.1,hq.1,hl,hq.2.eventually_lt_const Match.Shells.params.posD]
      with n hn hs hg hd
    exact Prediction.approximate hg.1 (Match.map_centered (A n) hn.1 hn.2.1)
      hs.1 hs.2 hd
  let D := fun n => if h : ∃ D, Q n D then h.choose else (0 : Sq n)
  refine ⟨D,?_⟩
  filter_upwards [h] with n hn
  change Q n (D n)
  rw [show D n = hn.choose by unfold D; rw [dite_eq_left hn]]
  exact hn.choose_spec

/-- Zero-regime upper estimate, keeping the row factor of the given PSD
approximation for the subsequent spectral argument. -/
theorem zero_row_upper {f : Family} {A : Basis} (hf : Regime f 0) (ha : Near f A)
    (D : ∀ n, Sq n) (hd : ∀ᶠ n in atTop, (D n).PosSemidef ∧ (D n).trace ≤ 1 ∧
      (∀ i, 2 * Real.log (1 / eta (reframe f A) n) * D n i i ≤ 3) ∧
      ‖(3:ℝ) • cov (reframe f A n) - 1 + (2 * entropyScale (eta (reframe f A) n)) • D n‖ ≤
        entropyScale (eta (reframe f A) n) * Prediction.error (eta (reframe f A) n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dc (f n) ≤ dimensionless f n *
        ((Correction.rows (D n) / Real.sqrt n) / Real.sqrt (6 * Real.pi) + ε) := by
  intro ε hε
  filter_upwards [ZeroRow.upper hf ha (D := D) hd ε hε] with n hn
  have hb : Transition.bound 0 = 1 / Real.sqrt (6 * Real.pi) := by simp [Transition.bound]
  simpa only [ZeroRow.leading,hb,← mul_div_assoc,mul_one] using hn

/-- The upper half of the zero endpoint of §15, after using the unit
trace budget to bound the row factor. -/
theorem ZeroRow.profile_upper {f : Family} (hf : Regime f 0) :
    Transition.upper 0 (distance f 0) ∧ Transition.upper 0 (leastEscape f 0) := by
  obtain ⟨A,ha⟩ := exists_near hf
  obtain ⟨D,hd⟩ := ZeroRow.approximation_exists hf ha
  have hu : Transition.upper 0 (distance f 0) := by
    intro ε hε
    filter_upwards [ZeroRow.upper hf ha hd ε hε,hd,positive_scale hf,eventually_gt_atTop 0]
      with n hn hD hp hdim
    have hr := (ZeroRow.leading_bound (D := D) hD.1 hD.2.1 hdim).2
    simp only [distance,Transition.cost]
    exact (div_le_iff₀' hp).mpr (hn.trans (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) hp.le))
  exact ⟨hu,upper_escape hf hu⟩

end Diagonal.Transition
