-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.RotateRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Correction
open Envelope
variable {n : ℕ} {f : Density n}

theorem prescribe (hf : IsLaw f) (T : Frame n) (Z D : Sq n) {K v : ℝ}
    (hv : 0 < v) (hs : v*K ≤ 1/2) (hz : ‖Z‖ ≤ K) (hd : Z + Zᵀ = D+D) :
    ∃ A : Frame n, Matched f A ∧ ‖perturb T A - (-v) • Z‖ / v ≤
      8 * (‖normalizedCov f T - 1 + (2*v) • D‖ / v + v*K^2) := by
  have hh : ‖(-v) • Z‖ ≤ v*K := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left hz hv.le
  obtain ⟨A,hA,he⟩ := perturbation hf T ((-v) • Z) (hh.trans hs)
  have heq : (-v) • Z + ((-v) • Z)ᵀ = -((2*v) • D) := by
    rw [transpose_smul,← smul_add,hd,← two_smul ℝ D,smul_smul,neg_mul,neg_smul]
    rw [mul_comm]
  rw [heq,sub_neg_eq_add] at he
  refine ⟨A,hA,(div_le_iff₀ hv).mpr (he.trans ?_)⟩
  rw [mul_assoc (8:ℝ),add_mul,div_mul_cancel₀ _ hv.ne']
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2]

variable {N : Dims} {v : ℕ → ℝ} {K b : ℝ}

/-- A prescribed first-order perturbation is realized by actual matching
frames. This relative estimate allows the scale to vanish arbitrarily
fast compared to the dimension. -/
theorem realize (f : ∀ i, Density (N i)) (T : ∀ i, Frame (N i))
    (D Z : ∀ i, Sq (N i)) (hf : ∀ᶠ i in atTop, IsLaw (f i))
    (hp : ∀ᶠ i in atTop, 0 < v i) (hv : Tendsto v atTop (𝓝 0))
    (hz : ∀ᶠ i in atTop, ‖Z i‖ ≤ K ∧ Z i + (Z i)ᵀ = D i + D i)
    (he : Tendsto (fun i => ‖normalizedCov (f i) (T i) - 1 + (2*v i) • D i‖ / v i)
      atTop (𝓝 0)) :
    ∃ A : ∀ i, Frame (N i), (∀ᶠ i in atTop, Matched (f i) (A i)) ∧
      Tendsto (fun i => ‖perturb (T i) (A i) - (-v i) • Z i‖ / v i) atTop (𝓝 0) := by
  let r := fun i => 8 * (‖normalizedCov (f i) (T i) - 1 + (2*v i) • D i‖ / v i + v i*K^2)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero,mul_zero] using (he.add (hv.mul_const (K^2))).const_mul 8
  have hK : Tendsto (fun i => v i*K) atTop (𝓝 0) := by simpa using hv.mul_const K
  let P (i : ℕ) (A : Frame (N i)) :=
    Matched (f i) A ∧ ‖perturb (T i) A - (-v i) • Z i‖ / v i ≤ r i
  have ha : ∀ᶠ i in atTop, ∃ A, P i A := by
    filter_upwards [hf,hp,hK.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),hz]
      with i hi hi' hk hz'
    exact prescribe hi (T i) (Z i) (D i) hi' hk.le hz'.1 hz'.2
  classical
  let A := fun i => if h : ∃ A, P i A then h.choose else LinearEquiv.refl ℝ _
  have hA : ∀ᶠ i in atTop, P i (A i) := ha.mono (fun i hi => by
    unfold A
    rw [dite_eq_left hi]
    exact hi.choose_spec)
  refine ⟨A,hA.mono fun _ h => h.1, squeeze_zero' ?_ (hA.mono fun _ h => h.2) hr⟩
  exact hp.mono fun _ h => div_nonneg (norm_nonneg _) h.le

/-- The relative estimate gives regularity of the exact perturbations. -/
theorem regular (P Z : ∀ i, Sq (N i))
    (hp : ∀ᶠ i in atTop, 0 < v i) (hv : Tendsto v atTop (𝓝 0))
    (hb : Tendsto (fun i => Real.sqrt (N i) * v i) atTop (𝓝 b))
    (hz : ∀ᶠ i in atTop, ‖Z i‖ ≤ K ∧ diagCost (Z i) ≤ 1)
    (he : Tendsto (fun i => ‖P i - (-v i) • Z i‖ / v i) atTop (𝓝 0)) :
    Regular (N := N) P (fun _ => Finset.univ) ∧
    Tendsto (fun i => rows (erase (P i) Finset.univ - (-v i) • Z i)) atTop (𝓝 0) := by
  let R := fun i => P i - (-v i) • Z i
  have hs : Tendsto (fun i => Real.sqrt (N i)*‖R i‖) atTop (𝓝 0) := by
    have h := hb.mul he
    rw [mul_zero] at h
    refine h.congr' (hp.mono fun i hi => ?_)
    rw [mul_assoc,mul_div_cancel₀ _ hi.ne']
  have hr : Tendsto (fun i => rows (R i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Match.rows_nonneg _) (fun _ => row_cost _) hs
  have hest : ∀ᶠ i in atTop, ‖P i‖ ≤ v i*(1+K) ∧ diagCost (P i) ≤ rows (R i) + v i := by
    filter_upwards [hp,hz,he.eventually_lt_const zero_lt_one] with i hi hz' hl
    have hh : ‖R i‖ ≤ v i := (div_lt_one hi).mp hl |>.le
    have hid : P i = R i + (-v i) • Z i := (sub_add_cancel _ _).symm
    constructor
    · rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hi,mul_add,mul_one]
      exact add_le_add hh (mul_le_mul_of_nonneg_left hz'.1 hi.le)
    rw [hid]
    refine (diag_cost_add _ _).trans (add_le_add (diag_cost _) ?_)
    rw [diag_smul,abs_neg,abs_of_pos hi]
    exact mul_le_of_le_one_right hi.le hz'.2
  have hd : Tendsto (fun i => diagCost (P i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hest.mono fun _ h => h.2) ?_
    simpa using hr.add hv
  refine ⟨⟨⟨b*(1+K)+1,?_⟩,?_,hd⟩,?_⟩
  · filter_upwards [hest,(hb.mul_const (1+K)).eventually_lt_const
      (lt_add_of_pos_right _ zero_lt_one)] with i hi hl
    exact (row_cost (P i)).trans ((mul_le_mul_of_nonneg_left hi.1 (Real.sqrt_nonneg _)).trans
      (by rw [← mul_assoc]; exact hl.le))
  · intro δ hδ
    have h : Tendsto (fun i => v i*(1+K)) atTop (𝓝 0) := by simpa using hv.mul_const (1+K)
    filter_upwards [hest,h.eventually_lt_const hδ] with i hi hl
    exact fun j _ => (row_le (P i) j).trans (hi.1.trans hl.le)
  · refine squeeze_zero (fun _ => Match.rows_nonneg _) (fun i => ?_)
      (show Tendsto (fun i => diagCost (P i) + rows (R i)) atTop (𝓝 0) by simpa using hd.add hr)
    have h := rows_add (erase (P i) Finset.univ - P i) (R i)
    rw [removed_diagonal,show erase (P i) Finset.univ - P i + R i =
      erase (P i) Finset.univ - (-v i) • Z i by unfold R; abel] at h
    exact h

end Diagonal.Correction
