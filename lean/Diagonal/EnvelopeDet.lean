-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeFrame
public import Diagonal.EnvelopeLower
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
open scoped Matrix.Norms.Frobenius
open LogConcaveEntropy278.Affine

variable {n : ℕ} {b : ℝ}

theorem frob_sq (A : Sq n) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobenius_norm_def, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem trace_bound (A : Sq n) : |A.trace| ≤ Real.sqrt n * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), frob_sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => A i i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => A i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (by positivity))

private theorem frob_symmetric {A : Sq n} (ha : Aᵀ = A) :
    ‖A‖^2 = (A * A).trace := by
  calc
    _ = (A * Aᵀ).trace := by rw [frob_sq]; simp [trace, Matrix.mul_apply, pow_two]
    _ = _ := by rw [ha]

theorem frob_diag {A U : Sq n} {l : V n} (ha : Aᵀ = A) (hU : U * Uᵀ = 1)
    (hu : Uᵀ * U = 1) (hd : A * U = U * diagonal l) : ‖A‖^2 = ∑ i, l i ^ 2 := by
  rw [frob_symmetric ha]
  calc
    _ = ((A * A) * (U * Uᵀ)).trace := by rw [hU, Matrix.mul_one]
    _ = (Uᵀ * (A * (A * U))).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc A]
    _ = _ := by
      rw [hd, ← Matrix.mul_assoc A, hd, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hu,
        Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal]
      simp [pow_two]

theorem frob_le_trace {A : Sq n} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  obtain ⟨U,l,hU,hu,hd,hl,ht⟩ := psd_eigenbasis hA
  apply le_of_sq_le_sq _ hA.trace_nonneg
  rw [frob_diag (isHermitian_iff_isSymm.mp hA.isHermitian).eq hU hu hd, ← ht]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hl i)

private theorem log_scalar {x : ℝ} (h : (x - 1)^2 ≤ 1/4) :
    |Real.log x - (x - 1)| ≤ 2 * (x - 1)^2 := by
  have hx : 1/2 ≤ x := by nlinarith
  have hp : 0 < x := by linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hp))]
  apply le_of_mul_le_mul_left _ hp
  have ht := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at ht
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (x - 1))]

theorem log_error {A : Sq n} (hA : A.PosSemidef) (hs : ‖A - 1‖^2 ≤ 1/4) :
    |Real.log A.det - (A - 1).trace| ≤ 2 * ‖A - 1‖^2 := by
  let U := hA.1.eigenvectorUnitary
  let l := hA.1.eigenvalues
  have hstar : U.valᵀ = star U.val := by ext i j; simp
  have hd : A * U.val = U.val * diagonal l := by
    have he : A = U.val * diagonal l * star U.val := by
      simpa [Unitary.conjStarAlgAut_apply, U, l] using hA.1.spectral_theorem
    calc
      _ = U.val * diagonal l * star U.val * U.val := congrArg (· * U.val) he
      _ = _ := by rw [Matrix.mul_assoc, U.property.1, Matrix.mul_one]
  have hm : (A - 1) * U.val = U.val * diagonal (fun i => l i - 1) := by
    rw [Matrix.sub_mul, hd, Matrix.one_mul,
      show diagonal (fun i => l i - 1) = diagonal l - 1 by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.mul_sub, Matrix.mul_one]
  have hn : ‖A - 1‖ ^ 2 = ∑ i, (l i - 1)^2 :=
    frob_diag (by rw [transpose_sub, transpose_one, (isHermitian_iff_isSymm.mp hA.1).eq])
      (by rw [hstar]; exact U.property.2) (by rw [hstar]; exact U.property.1) hm
  rw [hn] at hs ⊢
  have hi (i : Fin n) : (l i - 1)^2 ≤ 1/4 :=
    (Finset.single_le_sum (f := fun i => (l i - 1)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hs
  have hd' : A.det = ∏ i, l i := by simpa [l] using hA.1.det_eq_prod_eigenvalues
  have ht : (A - 1).trace = ∑ i, (l i - 1) := by
    rw [trace_sub, hA.1.trace_eq_sum_eigenvalues]
    simp [l, Finset.sum_sub_distrib]
  rw [hd', ht, Real.log_prod (fun i _ => by nlinarith [hi i]), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => log_scalar (hi i))


/-- The covariance expansion (16.1), with the error measured in Frobenius norm. -/
def Expansion (b : ℝ) (M D : ∀ n, Sq n) : Prop :=
  (∀ᶠ n in atTop, (D n).PosSemidef ∧ (D n).trace ≤ 1) ∧
  Tendsto (fun n : ℕ => Real.sqrt n * ‖M n - 1 + (2 * b / Real.sqrt n) • D n‖)
    atTop (𝓝 0)

theorem expansion_small {M D : ∀ n, Sq n} (h : Expansion b M D) (hb : 0 < b) :
    Tendsto (fun n => ‖M n - 1‖) atTop (𝓝 0) ∧
    Tendsto (fun n => (M n - 1).trace) atTop (𝓝 0) := by
  let r (n : ℕ) := 2 * b / Real.sqrt n
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let E (n : ℕ) := M n - 1 + r n • D n
  have hu : Tendsto (fun n : ℕ => Real.sqrt n * ‖E n‖ + r n) atTop (𝓝 0) := by
    simpa only [zero_add] using h.2.add hr
  have hbound : ∀ᶠ n in atTop, ‖M n - 1‖ ≤ Real.sqrt n * ‖E n‖ + r n ∧
      |(M n - 1).trace| ≤ Real.sqrt n * ‖E n‖ + r n := by
    filter_upwards [h.1, eventually_ge_atTop 1] with n hd hn
    have hnr : 0 ≤ r n := by unfold r; positivity
    have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hnD : ‖r n • D n‖ ≤ r n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnr]
      exact mul_le_of_le_one_right hnr ((frob_le_trace hd.1).trans hd.2)
    have htD : |(r n • D n).trace| ≤ r n := by
      rw [trace_smul, smul_eq_mul, abs_of_nonneg (mul_nonneg hnr hd.1.trace_nonneg)]
      exact mul_le_of_le_one_right hnr hd.2
    rw [show M n - 1 = E n - r n • D n from (add_sub_cancel_right _ _).symm, trace_sub]
    exact ⟨(norm_sub_le _ _).trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _) hs) hnD),
      (abs_sub _ _).trans (add_le_add (trace_bound _) htD)⟩
  exact ⟨squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hbound.mono fun _ t => t.1) hu,
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hbound.mono fun _ t => t.2) hu)⟩

theorem expansion_det {M D : ∀ n, Sq n} (h : Expansion b M D) (hb : 0 < b)
    (hp : ∀ᶠ n in atTop, (M n).PosSemidef) :
    Tendsto (fun n => (M n).det) atTop (𝓝 1) := by
  obtain ⟨hn, ht⟩ := expansion_small h hb
  have hsq : Tendsto (fun n => ‖M n - 1‖^2) atTop (𝓝 0) := by simpa using hn.pow 2
  have hsmall := hsq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  have herr : Tendsto (fun n => Real.log (M n).det - (M n - 1).trace) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (show ∀ᶠ n in atTop, |Real.log (M n).det - (M n - 1).trace| ≤ 2 * ‖M n - 1‖ ^ 2 from ?_)
    · simpa using hsq.const_mul 2
    · filter_upwards [hp, hsmall] with n hpn hsn
      exact log_error hpn hsn.le
  have hlog : Tendsto (fun n => Real.log (M n).det) atTop (𝓝 0) := by
    simpa using herr.add ht
  have he : Tendsto (fun n => Real.exp (Real.log (M n).det)) atTop (𝓝 1) := by
    simpa using hlog.rexp
  apply he.congr'
  filter_upwards [hp, hsmall] with n hpn hsn
  have hlt : ‖M n - 1‖ < 1 := by nlinarith
  have hinv : IsUnit (M n) := by
    have h' : ‖1 - M n‖ < 1 := by rwa [norm_sub_rev]
    simpa using (Units.oneSub (1 - M n) h').isUnit
  exact Real.exp_log (lt_of_le_of_ne hpn.det_nonneg ((isUnit_iff_isUnit_det _).mp hinv).ne_zero.symm)

variable {f : ∀ n, Density n} {T : ∀ n, Frame n} {D : ∀ n, Sq n}

def Approx (b : ℝ) (f : ∀ n, Density n) (T : ∀ n, Frame n) (D : ∀ n, Sq n) : Prop :=
  Tendsto (fun n => tv (f n) (reference (T n))) atTop (𝓝 0) ∧
  Expansion b (fun n => normalizedCov (f n) (T n)) D

theorem cost_zero (hf : Regime f b) (hb : 0 < b) (h : Approx b f T D) :
    Tendsto (fun n => cost (f n) (T n)) atTop (𝓝 0) := by
  have hd := expansion_det h.2 hb (by
    filter_upwards [hf.1] with n hn
    have ha := hn.1.cov_posDef.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 3)
    simpa [normalizedCov] using ha.mul_mul_conjTranspose_same (mat (T n).symm))
  simpa [cost] using (h.1.const_mul 2).add (hd.sqrt.sub_const 1).abs

theorem comparison (hf : Regime f b) (hb : 0 < b) (h : Approx b f T D) :
    Tendsto (fun n => 1 - dc (f n) - best (f n) (T n)) atTop (𝓝 0) ∧
    Tendsto (fun n => dc (f n) - ec (f n)) atTop (𝓝 0) := by
  have hc := cost_zero hf hb h
  have hdc : Tendsto (fun n => 1 - dc (f n) - best (f n) (T n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero'
      (Eventually.of_forall fun _ => abs_nonneg _) (hf.1.mono fun n hn => dc_best hn.1 _) hc)
  have hec : Tendsto (fun n => 1 - ec (f n) - best (f n) (T n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero'
      (Eventually.of_forall fun _ => abs_nonneg _) (hf.1.mono fun n hn => ec_best hn.1 _) hc)
  exact ⟨hdc, by simpa using hec.sub hdc⟩

end Envelope
end Diagonal

