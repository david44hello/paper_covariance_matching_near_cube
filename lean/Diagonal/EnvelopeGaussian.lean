-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

/-! The Gaussian optimization in §16. The model type only indexes the infimum.
The payoff and its skew optimization are also defined for subprobabilities
and unnormalized positive matrices, as needed after compression. -/


def equalModel (k : ℕ) (hk : 0 < k) : GaussianModel where
  k := k
  hk := hk
  p := fun _ => (k : ℝ)⁻¹
  positive := by intro i; positivity
  total := by simp [hk.ne']
  C := (k : ℝ)⁻¹ • (1 : Sq k)
  psd := PosSemidef.one.smul (by positivity)
  tr := by simp [trace_smul, hk.ne']

instance : Nonempty GaussianModel := ⟨equalModel 1 (by decide)⟩

variable {k : ℕ} {b : ℝ}

def skewZero (k : ℕ) : Skew k := ⟨0, by simp⟩
instance : Nonempty (Skew k) := ⟨skewZero k⟩


namespace Envelope

theorem kernel_pos (b : ℝ) (p y : V k) : 0 < kernel16 b p y := Real.exp_pos _

theorem kernel_le_one (hb : 0 ≤ b) (p y : V k) : kernel16 b p y ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ => by positivity)

@[fun_prop] theorem kernel_continuous (b : ℝ) (p : V k) :
    Continuous (kernel16 b p) := by unfold kernel16; fun_prop

theorem mulVec_cont (A : Sq k) : Continuous (A.mulVec) := by
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct]
  fun_prop

theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) : Integrable f μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]; exact hu x)

theorem kernel_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → V k} (hb : 0 ≤ b) (p : V k) (hg : Measurable g) :
    Integrable (fun x => kernel16 b p (g x)) μ :=
  bounded_integrable ((kernel_continuous b p).measurable.comp hg)
    (fun _ => (kernel_pos _ _ _).le) (fun _ => kernel_le_one hb _ _)

theorem payoff_nonneg (b : ℝ) (p : V k) (A : Sq k) : 0 ≤ payoff b p A :=
  integral_nonneg fun _ => (kernel_pos _ _ _).le

theorem payoff_le_one (hb : 0 ≤ b) (p : V k) (A : Sq k) : payoff b p A ≤ 1 := by
  have h := integral_mono (μ := normalVec k)
    (kernel_integrable hb p (mulVec_cont A).measurable)
    (integrable_const (1 : ℝ)) (fun _ => kernel_le_one hb p _)
  simpa [payoff] using h

theorem payoff_le_F (hb : 0 ≤ b) (p : V k) (C : Sq k) (W : Skew k) :
    payoff b p (C + W.val) ≤ F b p C :=
  le_ciSup (f := fun W : Skew k => payoff b p (C + W.val))
    ⟨1, by rintro _ ⟨w, rfl⟩; exact payoff_le_one hb p _⟩ W

theorem unrotated_le_F (hb : 0 ≤ b) (p : V k) (C : Sq k) :
    payoff b p C ≤ F b p C := by
  simpa [skewZero] using payoff_le_F hb p C (skewZero k)

theorem F_le_one (hb : 0 ≤ b) (p : V k) (C : Sq k) : F b p C ≤ 1 :=
  ciSup_le fun _ => payoff_le_one hb p _

theorem F_nonneg (hb : 0 ≤ b) (p : V k) (C : Sq k) : 0 ≤ F b p C :=
  (payoff_nonneg b p C).trans (unrotated_le_F hb p C)

theorem Psi_le_F (hb : 0 ≤ b) (M : GaussianModel) : Psi b ≤ F b M.p M.C :=
  ciInf_le (f := fun M : GaussianModel => F b M.p M.C)
    ⟨0, by rintro _ ⟨m, rfl⟩; exact F_nonneg hb _ _⟩ M

theorem Psi_le_one (hb : 0 ≤ b) : Psi b ≤ 1 :=
  (Psi_le_F hb (equalModel 1 (by decide))).trans (F_le_one hb _ _)

theorem Psi_nonneg (hb : 0 ≤ b) : 0 ≤ Psi b :=
  le_ciInf fun _ => F_nonneg hb _ _

theorem payoff_compare (hb : 0 ≤ b) {q p : V k} (hp : ∀ i, q i ≤ p i)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (A : Sq k) :
    payoff b p A ≤ payoff b q (c • A) := by
  refine integral_mono (kernel_integrable hb p (mulVec_cont A).measurable)
    (kernel_integrable hb q (mulVec_cont _).measurable) ?_
  intro g
  unfold kernel16
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  rw [smul_mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul (Real.sqrt_le_sqrt (hp i))
    (mul_le_of_le_one_left (abs_nonneg _) hc') (by positivity) (by positivity)

/-- Normalize the retained blocks, including the trace zero case. The skew
matrix must be rescaled along with the positive part. -/
theorem Psi_le_compression (hb : 0 ≤ b) {q : V k} (hk : 0 < k)
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i ≤ 1) {C : Sq k}
    (hC : C.PosSemidef) (ht : C.trace ≤ 1) : Psi b ≤ F b q C := by
  rcases hC.trace_nonneg.eq_or_lt with h0 | h0
  · rw [hC.trace_eq_zero_iff.mp h0.symm]
    refine (Psi_le_one hb).trans (le_trans ?_ (unrotated_le_F hb q 0))
    simp [payoff, kernel16]
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hsum : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  let M : GaussianModel :=
    { k := k, hk := hk, p := fun i => q i / ∑ j, q j,
      positive := fun i => div_pos (hq i) hsum,
      total := by rw [← Finset.sum_div, div_self hsum.ne'],
      C := C.trace⁻¹ • C, psd := hC.smul (by positivity),
      tr := by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ h0.ne'] }
  refine (Psi_le_F hb M).trans (ciSup_le fun W => ?_)
  let T : Skew k := ⟨C.trace • W.val, by rw [transpose_smul, W.property, smul_neg]⟩
  have hp : ∀ i, q i ≤ M.p i := fun i => le_div_self (hq i).le hsum hs
  refine (payoff_compare hb hp h0.le ht (M.C + W.val)).trans ?_
  change payoff b q (C.trace • (C.trace⁻¹ • C + W.val)) ≤ _
  rw [smul_add, smul_inv_smul₀ h0.ne']
  exact payoff_le_F hb q C T

end Envelope
end Diagonal
