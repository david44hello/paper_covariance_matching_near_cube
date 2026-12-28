-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ZeroRowRates
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Transition.ZeroRow
open Envelope Crossing
variable {n : ℕ}

variable {f : Family} {A : Basis} {D : Matrices}

/-- Pass from regularity of the realized correction and the convergence
of its erased rows to small total row length in the zero regime. -/
theorem total_zero (P : Matrices) (v : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, (D n).PosSemidef ∧ (D n).trace ≤ 1)
    (hp : ∀ᶠ n in atTop, 0 < v n)
    (hb : Tendsto (fun n : ℕ => Real.sqrt n * v n) atTop (𝓝 0))
    (hr : Regular (N := id) P (fun _ => Finset.univ))
    (he : Tendsto (fun n => Correction.rows (Envelope.erase (P n) Finset.univ - (-v n) • D n))
      atTop (𝓝 0)) :
    Tendsto (fun n => total (P n) Finset.univ) atTop (𝓝 0) := by
  have hdiag : Tendsto (fun n => Correction.diagCost (P n)) atTop (𝓝 0) := hr.2.2
  have hlim := hdiag.add (he.add hb)
  rw [add_zero,add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => total_nn _ _) ?_ hlim
  filter_upwards [hp,hd] with n hn hD
  let E := Envelope.erase (P n) Finset.univ
  have h1 := rows_sub (P n) E
  rw [← neg_sub E (P n),rows_neg,Correction.removed_diagonal] at h1
  have h2 := rows_sub E ((-v n) • D n)
  rw [Correction.rows_smul,abs_neg,abs_of_pos hn,mul_comm (v n)] at h2
  have h3 := mul_le_mul_of_nonneg_right (rows_le hD.1 hD.2) hn.le
  exact h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl h3)))

def relative (f : Family) (A U : Basis) (D : Matrices) (n : ℕ) :=
  ‖perturb (frame A n) (U n) - (-tau f A n) • D n‖ / tau f A n

/-- We prescribe the symmetric correction itself. No spectral gap or
lower bound on the size of the perturbation relative to 1/n is needed. -/
theorem realization (hf : Regime f 0) (ha : Near f A) (hd : Approximation f A D) :
    ∃ U : Basis, (∀ᶠ n in atTop, Matched (f n) (U n)) ∧
      Tendsto (relative f A U D) atTop (𝓝 0) ∧
      Tendsto (fun n => total (perturb (frame A n) (U n)) Finset.univ) atTop (𝓝 0) := by
  have h1 : ∀ᶠ n in atTop, ‖D n‖ ≤ 1 ∧ D n + (D n)ᵀ = D n + D n := by
    filter_upwards [hd] with n hn
    refine ⟨(frob_le_trace hn.1).trans hn.2.1,?_⟩
    rw [(Matrix.isHermitian_iff_isSymm.mp hn.1.isHermitian).eq]
  have h2 : ∀ᶠ n in atTop, ‖D n‖ ≤ 1 ∧ Correction.diagCost (D n) ≤ 1 := by
    filter_upwards [hd,h1] with n hn h
    exact ⟨h.1,(diag_cost hn.1).le.trans hn.2.1⟩
  obtain ⟨U,hm,he⟩ := Correction.realize (N := id) f (frame A) D D
    (hf.1.mono fun _ h => h.1) (pos hf ha) (tau_zero hf ha) h1 (normalized_error hf ha hd)
  let P := fun n => perturb (frame A n) (U n)
  have hb : Tendsto (fun n : ℕ => Real.sqrt n * tau f A n) atTop (𝓝 0) := size_zero hf ha
  obtain ⟨hr,hw⟩ := Correction.regular (N := id) P D (pos hf ha) (tau_zero hf ha) hb h2 he
  exact ⟨U,hm,he,total_zero P _ (hd.mono (fun _ h => ⟨h.1,h.2.1⟩)) (pos hf ha) hb hr hw⟩

def leading (D : Matrices) (n : ℕ) :=
  Correction.rows (D n) / Real.sqrt n * Transition.bound 0

theorem leading_bound {n : ℕ} (hd : (D n).PosSemidef) (ht : (D n).trace ≤ 1)
    (hn : 0 < n) : 0 ≤ leading D n ∧ leading D n ≤ Transition.bound 0 := by
  have h0 : 0 ≤ Transition.bound 0 := by rw [Transition.bound,ite_eq_left rfl]; positivity
  have hp : 0 ≤ Correction.rows (D n) := Match.rows_nonneg _
  exact ⟨mul_nonneg (div_nonneg hp (Real.sqrt_nonneg _)) h0,
    mul_le_of_le_one_left h0 ((div_le_one (by positivity : 0 < Real.sqrt n)).mpr (rows_le hd ht))⟩

theorem scaled_upper (hf : Regime f 0) (ha : Near f A) (hd : Approximation f A D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, dc (f n) ≤ size f A n * (leading D n + ε/2 + w n) := by
  obtain ⟨U,hm,he,ht⟩ := realization hf ha hd
  let r := relative f A U D
  refine ⟨_,error_limit hf ha he,?_⟩
  filter_upwards [hf.1,hd,hm,root_top.eventually (eventually_ge_atTop 1),pos hf ha,
    (err_zero hf ha).eventually_le_const zero_lt_one,
    (size_zero hf ha).eventually_le_const (by norm_num : (0:ℝ) < 1/100),
    frame_le hf ha,he.eventually_le_const zero_lt_one,ht.eventually_le_const zero_lt_one,
    absolute_upper hf ha hd hε] with n hl hD hU hn hv herr hsmall htv hr htotal hclt
  have ha' : ‖normalizedCov (f n) (frame A n) - 1 + (2*tau f A n) • D n‖ ≤
      tau f A n * err f A n := by
    rw [cov_eq _ hl.1]
    exact hD.2.2.2
  have hr' : ‖perturb (frame A n) (U n) - (-tau f A n) • D n‖ ≤ tau f A n * r n :=
    (mul_div_cancel₀ _ hv.ne').symm.le
  exact finite_bound hl.1 _ _ hU hD.1 hD.2.1 hn hv herr hsmall htv ha' hr' hr htotal hclt

theorem transfer {a b w : ℝ} (hb : 0 ≤ b) (hb' : b ≤ Transition.bound 0) :
    a * (b + w) ≤ b + (|a-1| * Transition.bound 0 + a*w) := by
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (a-1)) hb,
    mul_le_mul_of_nonneg_left hb' (abs_nonneg (a-1))]

theorem upper (hf : Regime f 0) (ha : Near f A) (hd : Approximation f A D)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, dc (f n) ≤ dimensionless f n * (leading D n + ε) := by
  obtain ⟨w,hw,h⟩ := scaled_upper hf ha hd hε
  let k := fun n => size f A n / dimensionless f n
  have hk : Tendsto k atTop (𝓝 1) := size_ratio hf ha
  have ht : Tendsto (fun n => |k n - 1| * Transition.bound 0 + k n * (ε/2 + w n))
      atTop (𝓝 (ε/2)) := by
    simpa using ((hk.sub_const 1).abs.mul_const (Transition.bound 0)).add
      (hk.mul (hw.const_add (ε/2)))
  filter_upwards [h,hd,positive_scale hf,
    ht.eventually_le_const (by linarith : ε/2 < ε),eventually_gt_atTop 0]
    with n hn hD hpos he hdim
  obtain ⟨hb,hb'⟩ := leading_bound hD.1 hD.2.1 hdim
  have h1 := (transfer (a := k n) (w := ε/2+w n) hb hb').trans (add_le_add le_rfl he)
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [← mul_assoc,show dimensionless f n * k n = size f A n from mul_div_cancel₀ _ hpos.ne',
    ← add_assoc] at h2
  exact hn.trans h2

end Diagonal.Transition.ZeroRow

