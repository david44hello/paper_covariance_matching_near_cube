-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeNormal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {k : ℕ} {b : ℝ}

/-- Pair x with a-x. The two decreasing functions of |x| have differences
of the same sign, giving the centered maximum without differentiating. -/
theorem exp_abs_shift {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (∫ x, Real.exp (-r * |a - x|) ∂gaussianReal 0 1) ≤
      ∫ x, Real.exp (-r * |x|) ∂gaussianReal 0 1 := by
  let u := gaussianPDFReal 0 1
  let v := fun x : ℝ => Real.exp (-r * |x|)
  have hu {x y : ℝ} (h : |x| ≤ |y|) : u y ≤ u x := by
    have hx : x ^ 2 ≤ y ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) h 2
    simp only [u, gaussianPDFReal, sub_zero]
    gcongr
  have hv {x y : ℝ} (h : |x| ≤ |y|) : v y ≤ v x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hr))
  have hint {g : ℝ → ℝ} (hg : Measurable g) :
      Integrable (fun x => u x * v (g x)) := by
    refine (integrable_gaussianPDFReal 0 1).mono' (by unfold u v; fun_prop) ?_
    refine Eventually.of_forall fun x => ?_
    have hux := gaussianPDFReal_nonneg 0 1 x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hux (Real.exp_pos _).le)]
    apply mul_le_of_le_one_right hux
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (abs_nonneg _))
  let f := fun x => u x * v (a - x)
  let g := fun x => u x * v x
  have hf : Integrable f := hint (by fun_prop)
  have hg : Integrable g := hint (g := id) measurable_id
  have hpt (x : ℝ) : f x + f (a - x) ≤ g x + g (a - x) := by
    simp only [f, g, sub_sub_cancel]
    rcases le_total |x| |a - x| with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hv h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hv h))]
  have h := integral_mono (hf.add (hf.comp_sub_left a)) (hg.add (hg.comp_sub_left a)) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add hf (hf.comp_sub_left a), integral_add hg (hg.comp_sub_left a),
    integral_sub_left_eq_self, integral_sub_left_eq_self] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ x, f x) ≤ ∫ x, g x
  linarith

theorem scalar_shift {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (z : ℝ) :
    (∫ x, Real.exp (-r * |c * x + z|) ∂gaussianReal 0 1) ≤
      ∫ x, Real.exp (-(r * c) * |x|) ∂gaussianReal 0 1 := by
  refine le_trans (le_of_eq ?_) (exp_abs_shift (mul_nonneg hr hc.le) (-z / c))
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : |c * x + z| = c * |-z / c - x| := by
    conv_rhs => lhs; rw [← abs_of_pos hc]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hc.ne', show -z - c * x = -(c * x + z) by ring, abs_neg]
  dsimp only
  rw [he]
  congr 1
  ring

/-- Tensorization over coordinates of the shifted isotropic normal. -/
theorem flat_shift (hk : 0 < k) (hb : 0 ≤ b) (z : V k) :
    (∫ x, kernel16 b (fun _ : Fin k => (k : ℝ)⁻¹) ((k : ℝ)⁻¹ • x + z) ∂normalVec k) ≤
    Phi (b / ((k : ℝ) * Real.sqrt k)) ^ k := by
  let c := (k : ℝ)⁻¹
  let r := b / (2 * Real.sqrt 3) * Real.sqrt c
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  let f (i : Fin k) (x : ℝ) := Real.exp (-r * |c * x + z i|)
  have he (x : V k) :
      kernel16 b (fun _ : Fin k => c) (c • x + z) = ∏ i, f i (x i) := by
    unfold kernel16 f
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
    ring
  have heq : r * c = b / ((k : ℝ) * Real.sqrt k) / (2 * Real.sqrt 3) := by
    unfold r c
    rw [Real.sqrt_inv]
    ring
  calc
    _ = ∫ x, ∏ i, f i (x i) ∂normalVec k := by simp_rw [← he]; rfl
    _ = ∏ i, ∫ x, f i x ∂gaussianReal 0 1 := integral_fintype_prod_eq_prod f
    _ ≤ ∏ _i : Fin k, Phi (b / ((k : ℝ) * Real.sqrt k)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      intro i _
      simpa only [Phi, heq, f] using scalar_shift hr hc (z i)
    _ = _ := by simp

theorem flat_payoff (hk : 0 < k) (hb : 0 ≤ b) (W : Skew k) :
    payoff b (fun _ : Fin k => (k : ℝ)⁻¹) ((k : ℝ)⁻¹ • (1 : Sq k) + W.val) ≤
      Phi (b / ((k : ℝ) * Real.sqrt k)) ^ k := by
  let c := (k : ℝ)⁻¹
  let p : V k := fun _ => c
  let A := c • (1 : Sq k) + W.val
  let g := fun z : V k × V k => c • z.1 + W.val *ᵥ z.2
  have hg : Continuous g :=
    (continuous_fst.const_smul c).add ((mulVec_cont W.val).comp continuous_snd)
  have hK := kernel_continuous b p
  have hint := kernel_integrable (μ := (normalVec k).prod (normalVec k)) hb p hg.measurable
  change (∫ x, kernel16 b p (A *ᵥ x) ∂normalVec k) ≤ _
  rw [← integral_map (mulVec_cont A).measurable.aemeasurable hK.aestronglyMeasurable,
      normal_skew c W, integral_map hg.measurable.aemeasurable hK.aestronglyMeasurable,
      integral_prod_symm _ hint]
  have h := integral_mono hint.integral_prod_right (integrable_const _)
    (fun y => flat_shift hk hb (W.val *ᵥ y))
  simpa using h

theorem Psi_le_flat (hb : 0 ≤ b) (k : ℕ) (hk : 0 < k) :
    Psi b ≤ Phi (b / ((k : ℝ) * Real.sqrt k)) ^ k :=
  (Psi_le_F hb (equalModel k hk)).trans (ciSup_le fun W => flat_payoff hk hb W)

/-- The upper envelope inequality with the printed power k^(3/2). -/
theorem Psi_le_inf (hb : 0 ≤ b) :
    Psi b ≤ ⨅ k : {k : ℕ // 1 ≤ k}, Phi (b / (k.val : ℝ) ^ (3 / 2 : ℝ)) ^ k.val := by
  let _ : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  refine le_ciInf fun k => ?_
  have hk : 0 < (k.val : ℝ) := by exact_mod_cast (show 0 < k.val from k.property)
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact Psi_le_flat hb _ k.property

end Envelope
end Diagonal
