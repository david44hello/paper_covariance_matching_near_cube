-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeNormal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
namespace Gram

/-! A positive-definite kernel argument in place of log-concavity of
Gaussian convolutions. A weighted box indicator provides an exact
factorization, including the case of singular transformations. -/

variable {k : ℕ} {b : ℝ}

def edge (w x : V k) : V k := fun i => Real.exp (2 * w i * x i)
def amp (w x : V k) : ℝ := Real.exp (-(w ⬝ᵥ x))
def feature (w x t : V k) : ℝ :=
  (Set.Icc 0 (edge w x)).indicator (fun _ => amp w x) t

theorem feature_meas (w : V k) : Measurable (Function.uncurry (feature w)) := by
  have he : Continuous (edge w) := by unfold edge; fun_prop
  have ha : Continuous (amp w) := by unfold amp dotProduct; fun_prop
  have hm : MeasurableSet {p : V k × V k | p.2 ∈ Icc 0 (edge w p.1)} :=
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (he.comp continuous_fst))).measurableSet
  exact (ha.measurable.comp measurable_fst).indicator hm

theorem feature_nonneg (w x t : V k) : 0 ≤ feature w x t :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem prod_integrable (w x y : V k) :
    Integrable (fun t => feature w x t * feature w y t) := by
  simp only [feature, ← Set.inter_indicator_mul, Icc_inter_Icc, sup_idem]
  exact (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator
    measurableSet_Icc

def weights (b : ℝ) (p : V k) : V k := fun i => b / (2 * Real.sqrt 3) * Real.sqrt (p i)

private theorem exp_inf {w x y : ℝ} (hw : 0 ≤ w) :
    Real.exp (2 * w * x) ⊓ Real.exp (2 * w * y) =
      Real.exp (w*x + w*y - w*|x-y|) := by
  rcases le_total x y with h | h
  · rw [inf_eq_left.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1
    ring
  · rw [inf_eq_right.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    ring

theorem representation (hb : 0 ≤ b) (p x y : V k) :
    (∫ t, feature (weights b p) x t * feature (weights b p) y t) = kernel16 b p (x-y) := by
  let w := weights b p
  have hw (i : Fin k) : 0 ≤ w i := by unfold w weights; positivity
  have he : (0 : V k) ≤ edge w x ⊓ edge w y := by
    intro i
    exact le_inf (Real.exp_pos _).le (Real.exp_pos _).le
  change (∫ t, feature w x t * feature w y t) = _
  simp only [feature, ← Set.inter_indicator_mul, Icc_inter_Icc, sup_idem]
  rw [integral_indicator_const _ measurableSet_Icc, Measure.real_def,
    Real.volume_Icc_pi_toReal he, smul_eq_mul]
  simp only [Pi.inf_apply, Pi.zero_apply, sub_zero, edge, exp_inf (hw _),
    ← Real.exp_sum, amp, ← Real.exp_add, kernel16, Pi.sub_apply]
  congr 1
  simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_add_distrib, w, weights,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Integrate the features of two independent variables first. -/
theorem factor (hb : 0 ≤ b) (p : V k) (X Y : V k → V k)
    (hX : Continuous X) (hY : Continuous Y) :
    let f := fun t => ∫ x, feature (weights b p) (X x) t ∂normalVec k
    let g := fun t => ∫ y, feature (weights b p) (Y y) t ∂normalVec k
    Integrable (fun t => f t * g t) ∧
      (∫ t, f t * g t) =
      ∫ z, kernel16 b p (X z.1 - Y z.2) ∂(normalVec k).prod (normalVec k) := by
  let μ := (normalVec k).prod (normalVec k)
  let w := weights b p
  let H := fun (z : V k × V k) t => feature w (X z.1) t * feature w (Y z.2) t
  have hm : Measurable (Function.uncurry H) := by
    exact ((feature_meas w).comp (((hX.measurable.comp measurable_fst).comp
      measurable_fst).prodMk measurable_snd)).mul ((feature_meas w).comp
      (((hY.measurable.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
  have he (z : V k × V k) : (∫ t, H z t) = kernel16 b p (X z.1 - Y z.2) :=
    representation hb p _ _
  have hi : Integrable (Function.uncurry H) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun z => prod_integrable w (X z.1) (Y z.2), ?_⟩
    have hn (z : V k × V k) (t : V k) : ‖H z t‖ = H z t := by
      exact Real.norm_of_nonneg (mul_nonneg (feature_nonneg w (X z.1) t) (feature_nonneg w (Y z.2) t))
    simp only [Function.uncurry_apply_pair, hn, he]
    exact kernel_integrable (g := fun z : V k × V k => X z.1 - Y z.2) hb p (by fun_prop)
  have hpair (t : V k) : (∫ z, H z t ∂μ) =
      (∫ x, feature w (X x) t ∂normalVec k) * ∫ y, feature w (Y y) t ∂normalVec k :=
    integral_prod_mul (fun x => feature w (X x) t) (fun y => feature w (Y y) t)
  constructor
  · have hh := hi.integral_prod_right
    simp only [Function.uncurry_apply_pair, hpair] at hh
    exact hh
  · have hh := integral_integral_swap hi
    simp_rw [he, hpair] at hh
    exact hh.symm


/-- Translating both factor variables leaves their difference unchanged.
Apply 2fg ≤ f² + g² to their two averaged features. -/
theorem compare (hb : 0 ≤ b) (p : V k) (X : V k → V k)
    (hX : Continuous X) (z : V k) :
    (∫ u, kernel16 b p (X u.1 - X u.2 + z) ∂(normalVec k).prod (normalVec k)) ≤
      ∫ u, kernel16 b p (X u.1 - X u.2) ∂(normalVec k).prod (normalVec k) := by
  let Y := fun x => X x + z
  have hY : Continuous Y := hX.add continuous_const
  let f := fun t => ∫ x, feature (weights b p) (X x) t ∂normalVec k
  let g := fun t => ∫ x, feature (weights b p) (Y x) t ∂normalVec k
  obtain ⟨hxx,h₁⟩ := factor hb p X X hX hX
  obtain ⟨hyy,h₂⟩ := factor hb p Y Y hY hY
  obtain ⟨hyx,h₃⟩ := factor hb p Y X hY hX
  have he (x y : V k) : Y x - Y y = X x - X y := by simp [Y]
  have he' (x y : V k) : Y x - X y = X x - X y + z := by unfold Y; abel
  simp_rw [he] at h₂
  simp_rw [he'] at h₃
  have h : (∫ t, g t * f t + g t * f t) ≤ ∫ t, f t * f t + g t * g t :=
    integral_mono (hyx.add hyx) (hxx.add hyy) (fun t => by
      change g t * f t + g t * f t ≤ f t * f t + g t * g t
      nlinarith [sq_nonneg (f t - g t)])
  unfold f g at h
  rw [integral_add hyx hyx, integral_add hxx hyy, h₁, h₂, h₃] at h
  linarith

end Gram

theorem gaussian_shift {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (p : V k) (A : Sq k) (z : V k) :
    (∫ g, kernel16 b p (A *ᵥ g + z) ∂normalVec k) ≤ payoff b p A := by
  let X := fun x => A *ᵥ ((Real.sqrt 2)⁻¹ • x)
  have hX : Continuous X := (mulVec_cont A).comp (show Continuous (fun x : V k => (Real.sqrt 2)⁻¹ • x) by fun_prop)
  let μ := (normalVec k).prod (normalVec k)
  let D := fun u : V k × V k => (Real.sqrt 2)⁻¹ • u.1 - (Real.sqrt 2)⁻¹ • u.2
  have hd : Continuous D := by unfold D; fun_prop
  have hi : μ.map D = normalVec k := normal_difference k
  have h (F : V k → ℝ) (hf : Continuous F) :
      (∫ g, F (A *ᵥ g) ∂normalVec k) = ∫ u, F (X u.1 - X u.2) ∂μ := by
    rw [← hi]
    refine (integral_map hd.measurable.aemeasurable (hf.comp (mulVec_cont A)).aestronglyMeasurable).trans ?_
    simp only [D, Function.comp_apply, mulVec_sub, X]
  rw [payoff, h (fun x => kernel16 b p (x + z)) (by fun_prop), h _ (kernel_continuous _ _)]
  exact Gram.compare hb p X hX z

end Envelope
end Diagonal

