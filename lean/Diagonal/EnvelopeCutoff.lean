-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeDet
public import Diagonal.EnvelopeDiagonal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
open scoped Matrix.Norms.Frobenius

/-- Near optimizers may be chosen with relative TV error at most d. -/
theorem near_reference {f : ∀ n, Density n} {b : ℝ} (hf : Regime f b) :
    ∃ T : ∀ n, Frame n, Tendsto (fun n => tv (f n) (reference (T n)) / d (f n)) atTop (𝓝 1) ∧
      Tendsto (fun n => tv (f n) (reference (T n))) atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ T : Frame n,
      0 < d (f n) → tv (f n) (reference T) < d (f n) + d (f n) ^ 2 := by
    let _ : Nonempty (Frame n) := ⟨LinearEquiv.refl ℝ (V n)⟩
    by_cases hd : 0 < d (f n)
    · obtain ⟨A, hA⟩ := exists_lt_of_ciInf_lt (f := fun A : Frame n => tv (f n) (reference A))
        (show d (f n) < d (f n) + d (f n)^2 from lt_add_of_pos_right _ (by positivity))
      exact ⟨A, fun _ => hA⟩
    · exact ⟨LinearEquiv.refl ℝ _, fun h => (hd h).elim⟩
  choose T hT using h
  have hd (n : ℕ) : d (f n) ≤ tv (f n) (reference (T n)) :=
    ciInf_le (f := fun A : Frame n => tv (f n) (reference A))
      ⟨0, by rintro _ ⟨A, rfl⟩; exact tv_nonneg _ _⟩ _
  refine ⟨T, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => 1 + d (f n)) atTop (𝓝 1) by simpa using hf.2.1.const_add 1) ?_ ?_
    · exact hf.1.mono fun n hn => (one_le_div hn.2.2).mpr (hd n)
    · filter_upwards [hf.1] with n hn
      exact (div_le_iff₀ hn.2.2).mpr (by nlinarith [hT n hn.2.2])
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.2.1
      (show Tendsto (fun n => d (f n) + d (f n)^2) atTop (𝓝 0) by
        simpa using hf.2.1.add (hf.2.1.pow 2)) (Eventually.of_forall hd) ?_
    exact hf.1.mono fun n hn => (hT n hn.2.2).le

/-- The fixed-cutoff consequence of the two moment estimates in §15.
No trace clipping or simultaneous choice of cutoffs is required here. -/
def Cutoff (b : ℝ) (M : ∀ n, Sq n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ A : Sq n,
    A.PosSemidef ∧ A.trace ≤ 1 + ε ∧
    Real.sqrt n * ‖M n - 1 + (2 * b / Real.sqrt n) • A‖ ≤ ε

theorem expansion_of_cutoff {b : ℝ} (hb : 0 < b) {M : ∀ n, Sq n}
    (hc : Cutoff b M) : ∃ D : ∀ n, Sq n, Expansion b M D := by
  classical
  let e (j : ℕ) := 1 / ((j : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep (j : ℕ) : 0 < e j := by unfold e; positivity
  obtain ⟨j, hj, ha⟩ := slow_choice (P := fun j n => ∃ A : Sq n,
    A.PosSemidef ∧ A.trace ≤ 1 + e j ∧
    Real.sqrt n * ‖M n - 1 + (2 * b / Real.sqrt n) • A‖ ≤ e j) (fun j => hc _ (hep j))
  let P (n : ℕ) (A : Sq n) := A.PosSemidef ∧ A.trace ≤ 1 + e (j n) ∧
    Real.sqrt n * ‖M n - 1 + (2 * b / Real.sqrt n) • A‖ ≤ e (j n)
  let A (n : ℕ) := if h : ∃ X, P n X then h.choose else 0
  have hA : ∀ᶠ n in atTop, P n (A n) := by
    filter_upwards [ha] with n hn
    change ∃ X, P n X at hn
    simp only [A, dite_eq_left hn]
    exact hn.choose_spec
  let D (n : ℕ) := (1 + e (j n))⁻¹ • A n
  have hd : ∀ᶠ n in atTop, (D n).PosSemidef ∧ (D n).trace ≤ 1 := by
    filter_upwards [hA] with n hn
    have hpos := hep (j n)
    refine ⟨hn.1.smul (by positivity), ?_⟩
    unfold D
    rw [trace_smul, smul_eq_mul]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + e (j n))).mpr (by simpa using hn.2.1)
  refine ⟨D, hd, squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (show Tendsto (fun n => e (j n) + 2 * b * e (j n)) atTop (𝓝 0) by
      simpa [Function.comp_def] using (he.comp hj).add ((he.comp hj).const_mul (2*b)))⟩
  filter_upwards [hA, hd, eventually_gt_atTop 0] with n hn hd' hn'
  have hp := hep (j n)
  have hr : 0 < Real.sqrt n := by positivity
  have heq : A n = (1 + e (j n)) • D n := (smul_inv_smul₀ (by positivity) _).symm
  let c := 2 * b / Real.sqrt n
  have herr : ‖c • e (j n) • D n‖ ≤ c * e (j n) := by
    have hc' : 0 ≤ c := by unfold c; positivity
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_nonneg hc']
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le
      ((frob_le_trace hd'.1).trans hd'.2)) hc'
  have hid : M n - 1 + c • D n =
      (M n - 1 + c • A n) - c • e (j n) • D n := by
    rw [heq, add_smul, one_smul, smul_add]
    abel
  change Real.sqrt n * ‖M n - 1 + c • D n‖ ≤ _
  rw [hid]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le).trans ?_
  rw [mul_add]
  refine add_le_add hn.2.2 ((mul_le_mul_of_nonneg_left herr hr.le).trans ?_)
  unfold c
  rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']

end Envelope
end Diagonal

