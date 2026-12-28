-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PathsLiftSource
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.PoincareApplication
open Affinity
variable {n : ℕ} {f F G : Density n} {P R : ℝ}

/-! The single outside inequality is stated after whitening, for compactly
supported C¹ tests. The norm on the Pi space is the sup norm, so we take
the Euclidean norm of the partial derivatives explicitly. -/


def Directional (F G : Density n) : Prop :=
  ∀ x v : V n, N v ≤ 1 → |deriv (fun t : ℝ => F (x + t • v)) 0| ≤ G x

theorem line_deriv (hF : ContDiff ℝ 1 F) (x v : V n) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact ((hF.differentiable one_ne_zero x).hasFDerivAt).comp_hasDerivAt_of_eq 0 h (by simp)

theorem grad_le (hF : ContDiff ℝ 1 F) (h : Directional F G) (x : V n) :
    N (grad F x) ≤ G x := by
  obtain ⟨v,hv,he⟩ := direction (grad F x)
  have hv' : (∑ i, v i • (Pi.single i 1 : V n)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he' : fderiv ℝ F x v = L v (grad F x) := by
    calc
      _ = fderiv ℝ F x (∑ i, v i • (Pi.single i 1 : V n)) := by rw [hv']
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,L,grad]
  have h' := h x v hv
  rw [(line_deriv hF x v).deriv,he',he,abs_of_nonneg (Paths.nnn _)] at h'
  exact h'

/-- The directional majorant controls a genuine integrable gradient energy. -/
theorem grad_energy (hf : IsLaw f) (hF : ContDiff ℝ 1 F) (hd : Directional F G)
    (hi : Integrable (fun x => G x ^ 2 * f x)) :
    Integrable (fun x => N (grad F x) ^ 2 * f x) ∧
    (∫ x, N (grad F x) ^ 2 * f x) ≤ (∫ x, G x ^ 2 * f x) := by
  have hc (i : Fin n) : Continuous (fun x => grad F x i) :=
    (hF.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk (continuous_const (y := (Pi.single i 1 : V n))))
  have hc' : Continuous (fun x => N (grad F x) ^ 2) := by
    simp_rw [Paths.N_sq]
    exact continuous_finsetSum _ fun i _ => (hc i).pow 2
  have h (x : V n) : N (grad F x) ^ 2 * f x ≤ G x ^ 2 * f x :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Paths.nnn _) (grad_le hF hd x) 2) (hf.nonneg _)
  have hj : Integrable (fun x => N (grad F x) ^ 2 * f x) := by
    refine hi.mono' (hc'.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x))]
    exact h x
  exact ⟨hj,integral_mono hj hi h⟩

section Cutoff

variable (b : ContDiffBump (0 : V n)) {D : ℝ}

def cut (r : ℝ) (F : Density n) (x : V n) := b (r • x) * F x

theorem cut_smooth (hF : ContDiff ℝ 1 F) (r : ℝ) : ContDiff ℝ 1 (cut b r F) :=
  (b.contDiff.comp (show ContDiff ℝ 1 (fun x : V n => r • x) by fun_prop)).mul hF

theorem cut_compact (F : Density n) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (cut b r F) :=
  (b.hasCompactSupport.comp_smul hr.ne').mul_right

/-- The derivative of the rescaled bump costs at most r D in every
Euclidean unit direction. D can depend on the ambient dimension. -/
theorem cut_directional (hD : ∀ y, ‖fderiv ℝ b y‖ ≤ D)
    (hF : ContDiff ℝ 1 F) (h : Directional F G) {r : ℝ} (hr : 0 < r) :
    Directional (cut b r F) (fun x => G x + r * D * |F x|) := by
  intro x v hv
  have hv' : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i => by simpa only [Real.norm_eq_abs] using coord_le hv i
  have hb : HasDerivAt (fun t : ℝ => b (r • (x + t • v)))
      (fderiv ℝ b (r • x) (r • v)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    exact (((show ContDiff ℝ 1 b from b.contDiff).differentiable one_ne_zero
      (r • x)).hasFDerivAt).comp_hasDerivAt_of_eq 0 (hl.const_smul r) (by simp)
  have hb' : |fderiv ℝ b (r • x) (r • v)| ≤ r * D := by
    rw [← Real.norm_eq_abs,mul_comm r]
    refine ((fderiv ℝ b (r • x)).le_opNorm _).trans ?_
    have hd := (norm_nonneg _).trans (hD 0)
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_mul (hD _) (mul_le_of_le_one_right hr.le hv') (by positivity) hd
  have hd := h x v hv
  rw [(line_deriv hF x v).deriv] at hd
  unfold cut
  change _ ≤ G x + r * D * |F x|
  rw [(hb.fun_mul (line_deriv hF x v)).deriv,zero_smul,add_zero,add_comm (G x)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans hd

theorem cut_limit (k : ℕ) (hi : Integrable (fun x => F x ^ k * f x)) :
    Tendsto (fun r : ℝ => ∫ x, cut b r F x ^ k * f x) (𝓝[>] 0)
      (𝓝 (∫ x, F x ^ k * f x)) := by
  have h (r : ℝ) (x : V n) : cut b r F x ^ k * f x = b (r • x) ^ k * (F x ^ k * f x) := by
    rw [cut,mul_pow,mul_assoc]
  simp_rw [h]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · refine .of_forall fun r => Continuous.aestronglyMeasurable
      (show Continuous (fun x : V n => b (r • x) ^ k) from
        (b.continuous.comp (by fun_prop : Continuous (fun x : V n => r • x))).pow k)
      |>.mul hi.aestronglyMeasurable
  · refine .of_forall fun r => .of_forall fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg b.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.nonneg b.le_one)
  · refine .of_forall fun x => ?_
    have hb : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
    have ht : Continuous (fun r : ℝ => b (r • x) ^ k * (F x ^ k * f x)) :=
      ((b.continuous.comp (by fun_prop : Continuous (fun r : ℝ => r • x))).pow k).mul
        continuous_const
    simpa only [zero_smul,hb,one_pow,one_mul] using (ht.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

end Cutoff

/-- Dominated convergence for the directional bound of the products.
The error in the gradient uses only the second moment of the test. -/
theorem energy_limit (hf : IsLaw f) (hF : Continuous F) (hG : Continuous G)
    (hi : Integrable (fun x => F x ^ 2 * f x))
    (hj : Integrable (fun x => G x ^ 2 * f x)) (D : ℝ) :
    (∀ r : ℝ, 0 < r → r < 1 → Integrable (fun x => (G x + r * D * |F x|) ^ 2 * f x)) ∧
    Tendsto (fun r : ℝ => ∫ x, (G x + r * D * |F x|) ^ 2 * f x) (𝓝[>] 0)
      (𝓝 (∫ x, G x ^ 2 * f x)) := by
  have hm (r : ℝ) : AEStronglyMeasurable (fun x => (G x + r * D * |F x|) ^ 2 * f x) volume :=
    ((hG.add (continuous_const.mul hF.abs)).pow 2).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable
  have H := (hj.const_mul 2).add (hi.const_mul (2 * D ^ 2))
  have hb (r : ℝ) (hr : 0 < r) (hr' : r < 1) (x : V n) :
      ‖(G x + r * D * |F x|) ^ 2 * f x‖ ≤ 2 * (G x ^ 2 * f x) + 2 * D ^ 2 * (F x ^ 2 * f x) := by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg _))]
    have he : (r * D * |F x|) ^ 2 ≤ D ^ 2 * F x ^ 2 := by
      rw [mul_pow,mul_pow,sq_abs,mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.le hr'.le)
    have hs : (G x + r * D * |F x|) ^ 2 ≤ 2 * G x ^ 2 + 2 * D ^ 2 * F x ^ 2 := by
      linarith only [sq_nonneg (G x - r * D * |F x|),he]
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hs (hf.nonneg x)
  refine ⟨fun r hr hr' => H.mono' (hm r) (.of_forall (hb r hr hr')),?_⟩
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) ?_ H ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
    exact .of_forall (hb r hr hr')
  · refine .of_forall fun x => ?_
    have ht : Continuous (fun r : ℝ => (G x + r * D * |F x|) ^ 2 * f x) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- Remove the compact support assumption using smooth cutoffs. -/
theorem finite_energy (hp : Poincare P) (hf : IsLaw f) (hr : 0 < R) (hop : Operator f R)
    (hF : ContDiff ℝ 1 F) (hG : Continuous G) (hd : Directional F G)
    (h₁ : Integrable (fun x => F x * f x)) (h₂ : Integrable (fun x => F x ^ 2 * f x))
    (h₃ : Integrable (fun x => G x ^ 2 * f x)) :
    (∫ x, F x ^ 2 * f x) ≤ (∫ x, F x * f x) ^ 2 + P * R ^ 2 * (∫ x, G x ^ 2 * f x) := by
  let b : ContDiffBump (0 : V n) := ⟨1,2,one_pos,one_lt_two⟩
  obtain ⟨D,hD⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((show ContDiff ℝ 1 b from b.contDiff).continuous_fderiv one_ne_zero)
  obtain ⟨hi,hl⟩ := energy_limit hf hF.continuous hG h₂ h₃ D
  have h₁' := cut_limit b (f := f) (F := F) 1 (by simpa using h₁)
  simp only [pow_one] at h₁'
  refine le_of_tendsto_of_tendsto (cut_limit b 2 h₂)
    ((h₁'.pow 2).add (hl.const_mul (P * R ^ 2))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr₀ hr₁
  have hc := cut_smooth b hF r
  refine (hp.2 hf R hr hop _ hc (cut_compact b F hr₀)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp.1.le (sq_nonneg _))))
  exact (grad_energy hf hc (cut_directional b hD hF hd hr₀) (hi r hr₀ hr₁)).2

end Diagonal.PoincareApplication
