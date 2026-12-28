-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ZeroRowDet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Transition.ZeroRow
open Envelope Crossing
variable {n : ℕ}

variable {f : Family} {A : Basis} {D : Matrices}

/-- The four conclusions supplied by Prediction.approximate, in the
coordinates specified by Near. -/
def Approximation (f : Family) (A : Basis) (D : Matrices) : Prop :=
  ∀ᶠ n in atTop, (D n).PosSemidef ∧ (D n).trace ≤ 1 ∧
    (∀ i, 2 * Real.log (1 / eta (reframe f A) n) * D n i i ≤ 3) ∧
    ‖(3:ℝ) • cov (reframe f A n) - 1 +
      (2 * entropyScale (eta (reframe f A) n)) • D n‖ ≤
        entropyScale (eta (reframe f A) n) * Prediction.error (eta (reframe f A) n)

def frame (A : Basis) : Basis := fun n => (A n).symm

def tau (f : Family) (A : Basis) (n : ℕ) := entropyScale (eta (reframe f A) n)
def size (f : Family) (A : Basis) (n : ℕ) := Real.sqrt n * tau f A n
def err (f : Family) (A : Basis) (n : ℕ) := Prediction.error (eta (reframe f A) n)

theorem frame_eq (f : Family) (A : Basis) (n : ℕ) :
    tv (f n) (reference (frame A n)) = eta (reframe f A) n := by
  rw [← Match.tv_pull]
  simp [frame,eta,reframe]

theorem cov_eq (A : Basis) {n : ℕ} (hf : IsLaw (f n)) :
    normalizedCov (f n) (frame A n) = (3:ℝ) • cov (reframe f A n) := by
  rw [normalized hf]
  simp [frame,reframe]

theorem pos (hf : Regime f 0) (ha : Near f A) : ∀ᶠ n in atTop, 0 < tau f A n := by
  filter_upwards [(near_law hf ha).1.1] with n hn
  exact mul_pos hn.1 (Real.log_pos (one_lt_one_div hn.1 hn.2))

theorem frame_le (hf : Regime f 0) (ha : Near f A) :
    ∀ᶠ n in atTop, tv (f n) (reference (frame A n)) ≤ tau f A n := by
  have hs := (near_law hf ha).1
  filter_upwards [hs.1,(CapScale.log_inv_atTop hs).eventually (eventually_ge_atTop 1)]
    with n hn hl
  rw [frame_eq]
  exact le_mul_of_one_le_right hn.1.le hl

theorem root_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem size_zero (hf : Regime f 0) (ha : Near f A) : Tendsto (size f A) atTop (𝓝 0) := by
  have h := CapScale.scale_of_ratio (small_d hf) hf.2.2 ha
  unfold size tau
  simpa only [CapScale.scale_eq] using h

theorem tau_zero (hf : Regime f 0) (ha : Near f A) : Tendsto (tau f A) atTop (𝓝 0) := by
  refine squeeze_zero' ((pos hf ha).mono fun _ h => h.le) ?_ (size_zero hf ha)
  filter_upwards [pos hf ha,root_top.eventually (eventually_ge_atTop 1)] with n hp hn
  exact le_mul_of_one_le_left hp.le hn

theorem size_ratio (hf : Regime f 0) (ha : Near f A) :
    Tendsto (fun n => size f A n / dimensionless f n) atTop (𝓝 1) := by
  have h := CapScale.entropyScale_ratio (small_d hf) ha
  unfold ratio at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [size,tau,dimensionless,CapScale.scale_eq,
    mul_div_mul_left _ _ (by positivity : Real.sqrt n ≠ 0)]

theorem err_zero (hf : Regime f 0) (ha : Near f A) : Tendsto (err f A) atTop (𝓝 0) :=
  Prediction.error_limit (near_law hf ha).1

theorem normalized_error (hf : Regime f 0) (ha : Near f A) (hd : Approximation f A D) :
    Tendsto (fun n => ‖normalizedCov (f n) (frame A n) - 1 + (2 * tau f A n) • D n‖ /
      tau f A n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (err_zero hf ha)
  · filter_upwards [pos hf ha] with n hp
    exact div_nonneg (norm_nonneg _) hp.le
  filter_upwards [hf.1,pos hf ha,hd] with n hl hp hn
  rw [cov_eq _ hl.1,div_le_iff₀' hp]
  exact hn.2.2.2

theorem absolute_upper (hf : Regime f 0) (ha : Near f A) (hd : Approximation f A D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, meanRows (D n) ≤
      Correction.rows (D n) * (2 * Transition.bound 0) + Real.sqrt n * ε := by
  obtain ⟨δ,hδ,h⟩ := matrix_absolute hε
  have ht := (CapScale.log_inv_atTop (near_law hf ha).1).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hd,ht.eventually (eventually_ge_atTop (3/δ^2)),
    ht.eventually (eventually_gt_atTop 0)] with n hn hu hl
  refine h _ hn.1 hn.2.1 (fun j => ?_)
  apply le_of_mul_le_mul_left _ hl
  exact (hn.2.2.1 j).trans ((div_le_iff₀ (by positivity : 0 < δ^2)).mp hu)

theorem error_limit (hf : Regime f 0) (ha : Near f A) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => remainder (size f A n) (err f A n) (r n) (Real.sqrt n)⁻¹)
      atTop (𝓝 0) := by
  have hw := root_top.inv_tendsto_atTop
  have h1 := (err_zero hf ha).add hr
  have h2 := (hr.add hw).add ((size_zero hf ha).const_mul 4)
  simpa [remainder] using (h1.add (hw.const_mul 23)).add (h2.const_mul crossingConst)

end Diagonal.Transition.ZeroRow

