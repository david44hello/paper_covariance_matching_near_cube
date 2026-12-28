-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Deletion
public import Diagonal.Shells
public import Diagonal.PriceEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Prediction
open Transition
variable {n : ℕ} {f : Density n}

def lost (f : Density n) := fun x => max (cube n x - f x) 0

theorem lost_deletion (hf : IsLaw f) (ht : 0 < tv f (cube n)) :
    Deletion (lost f) (tv f (cube n)) := by
  refine ⟨ht, fun _ => le_max_right _ _, fun x =>
    max_le (sub_le_self _ (hf.nonneg _)) ((cube_isLaw _).nonneg _),
    ((cube_isLaw n).integrable.sub hf.integrable).pos_part,?_⟩
  have h := omitted_mass hf ht
  simp only [omitted,integral_div] at h
  exact (div_eq_iff ht.ne').mp h |>.trans (one_mul _)

theorem lost_score (hf : IsLaw f) (hc : Centered f) :
    massScore (lost f) = externalError f - ((3:ℝ) • cov f - 1) := by
  have h {g : Density n} (hg : IsLaw g) (hm : Centered g) (i j : Fin n) :
      (∫ x, testEntry i j x * g x) = 3 * cov g i j - (1:Sq n) i j := by
    have hi := LogConcaveEntropy278.Affine.integrable_coord_mul
      hg.asLogLaw.law hg.finiteMoments i j
    simp only [testEntry,sub_mul,mul_assoc (3:ℝ)]
    rw [integral_sub (hi.const_mul 3) (hg.integrable.const_mul _),integral_const_mul,
      integral_const_mul,hg.mass,cov,Matrix.of_apply,show mean g = 0 from hm,mul_one]
    simp only [sub_zero]
  ext i j
  have he (x) : testEntry i j x * lost f x =
      testEntry i j x * max (f x - cube n x) 0 -
      testEntry i j x * f x + testEntry i j x * cube n x := by
    unfold lost
    rcases le_total (f x) (cube n x) with h'|h'
    · rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]; ring
    rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]; ring
  simp only [massScore,Matrix.of_apply,he]
  rw [integral_add ((int_ext hf i j).sub' (int_entry hf i j)) (int_entry (cube_isLaw n) i j),
    integral_sub (int_ext hf i j) (int_entry hf i j),h hf hc,h (cube_isLaw n) (cube_centered n),cube_cov]
  simp [Matrix.diagonal_apply,externalError,Matrix.one_apply]

open Match.Shells
def C := Match.exteriorC params.C params.c

theorem exterior_error (hf : IsLaw f) (ht : tv f (cube n) < params.D) :
    ‖externalError f‖ ≤ C * tv f (cube n) := by
  have he : ‖externalError f‖ = Match.frob (externalError f) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      ((Envelope.frob_sq _).trans (Match.frob_sq _).symm)
  rw [he]
  exact exterior_bound slices hf ht

def error (q : ℝ) := C / Real.log (1/q) + Real.sqrt 120 / Real.sqrt (Real.log (1/q))

theorem error_limit {q : ℕ → ℝ} (hq : small q) :
    Tendsto (fun n => error (q n)) atTop (𝓝 0) := by
  have hl := CapScale.log_inv_atTop hq
  have h1 : Tendsto (fun n => C / Real.log (1/q n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have h2 : Tendsto (fun n => Real.sqrt 120 / Real.sqrt (Real.log (1/q n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hl)
  simpa only [error,add_zero] using (h1.add h2)

theorem error_eq {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    entropyScale q * error q = C*q + q * Real.sqrt (120 * Real.log (1/q)) := by
  have h := Real.log_pos (one_lt_one_div hq hq')
  rw [error,entropyScale,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 120)]
  have hs := Real.sq_sqrt h.le
  have ht := Real.sqrt_pos.mpr h
  field_simp
  ring_nf
  rw [one_div] at hs
  rw [hs]

/-- The centered covariance has a uniform trace approximation at every
positive small mass. In particular, the error is relative even for b = 0. -/
theorem approximate (hf : IsLaw f) (hc : Centered f) (ht : 0 < tv f (cube n))
    (ht' : tv f (cube n) < 1) (hd : tv f (cube n) < params.D) :
    ∃ D : Sq n, D.PosSemidef ∧ D.trace ≤ 1 ∧
      (∀ i, 2 * Real.log (1 / tv f (cube n)) * D i i ≤ 3) ∧
      ‖(3:ℝ) • cov f - 1 + (2 * entropyScale (tv f (cube n))) • D‖ ≤
        entropyScale (tv f (cube n)) * error (tv f (cube n)) := by
  obtain ⟨M,hM,htr,hdiag,he⟩ := (lost_deletion hf ht).matrix
  let q := tv f (cube n)
  let r := 2 * Real.log (1/q)
  have hr : 0 < r := mul_pos (by norm_num) (Real.log_pos (one_lt_one_div ht ht'))
  refine ⟨r⁻¹ • M,hM.smul (inv_nonneg.mpr hr.le),?_,?_,?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul,inv_mul_le_iff₀ hr,mul_one]
    exact htr
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul]
    change r*(r⁻¹*M i i) ≤ 3
    rw [mul_inv_cancel_left₀ hr.ne']
    exact hdiag i
  rw [error_eq ht ht',smul_smul,show 2 * entropyScale q * r⁻¹ = q by
    rw [show 2 * entropyScale q = q*r by unfold r entropyScale; ring,mul_inv_cancel_right₀ hr.ne']]
  rw [lost_score hf hc] at he
  rw [show (3:ℝ) • cov f - 1 + q • M =
    externalError f - (externalError f - ((3:ℝ) • cov f - 1) - q • M) by abel]
  exact (norm_sub_le _ _).trans (add_le_add (exterior_error hf hd) he)

end Diagonal.Prediction
