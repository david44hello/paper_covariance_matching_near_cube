-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CrossingZeroAxis
public import Diagonal.CrossingNormal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Transition.ZeroRow
open Envelope Crossing
variable {n : ℕ}

open ProbabilityTheory

/-- The clipping argument of CrossingZeroAxis for arbitrary small entries,
including degenerate limits of the row variance. -/
theorem clip_upper {R : ℝ} (hR : 0 < R) (u : V n) (hu : energy u ≤ 1) :
    absoluteProjection u ≤ avg (fun x => clip R (u ⬝ᵥ x)) + 1/(3*R) := by
  have he : avg (fun x => (1/R)*(u ⬝ᵥ x)^2) ≤ 1/(3*R) := by
    rw [avg_mul, show avg (fun x => (u ⬝ᵥ x)^2) = energy u / 3 from Match.cube_second u]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ 1/R)).trans_eq (by ring)
  have hb (x : V n) : |u ⬝ᵥ x| ≤ clip R (u ⬝ᵥ x) + (1/R)*(u ⬝ᵥ x)^2 := by
    unfold clip
    generalize u ⬝ᵥ x = t
    rcases le_total |t| R with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]
    have ht : |t| ≤ (1/R)*t^2 := by
      rw [one_div,le_inv_mul_iff₀ hR]
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])
    linarith
  have hi : Good (fun x => clip R (u ⬝ᵥ x)) := good_cont (by unfold dotProduct; fun_prop)
  have hj : Good (fun x => (1/R)*(u ⬝ᵥ x)^2) := good_cont (by unfold dotProduct; fun_prop)
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← avg_add hi hj]
  exact avg_mono (good_cont (f := fun x => |u ⬝ᵥ x|) (by unfold dotProduct; fun_prop))
    (good_cont (by unfold dotProduct; fun_prop)) (fun x _ => hb x)

theorem clipped {R : ℝ} (hR : 0 < R) {N : Dims} (v : ∀ i, V (N i))
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (hv : ∀ᶠ i in atTop, ∀ j, |v i j| ≤ d i)
    {c : ℝ} (hc : Tendsto (fun i => energy (v i)) atTop (𝓝 (c^2))) :
    Tendsto (fun i => avg (fun x => clip R (v i ⬝ᵥ x))) atTop
      (𝓝 (∫ x : ℝ, clip R (c / Real.sqrt 3 * x) ∂gaussianReal 0 1)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (clip R) (clip_cont R) R
    (by intro x; rw [Real.norm_eq_abs,clip,abs_of_nonneg (le_min (abs_nonneg _) hR.le)]
        exact min_le_right _ _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (central_limit v hd hv hc) f
  have he (i : ℕ) : (∫ x, f x ∂(proj (v i) : Measure ℝ)) =
      avg (fun x => clip R (v i ⬝ᵥ x)) := by
    rw [proj,ProbabilityMeasure.toMeasure_map,integral_map
      (by apply Measurable.aemeasurable; unfold dotProduct; fun_prop)
      f.continuous.aestronglyMeasurable,int_μ]
    simp only [smul_eq_mul,mul_comm (cube _ _)]
    rfl
  simp_rw [he] at h
  rw [gauss,ProbabilityMeasure.toMeasure_map,integral_map
    (by apply Measurable.aemeasurable; fun_prop) f.continuous.aestronglyMeasurable] at h
  exact h

theorem gaussian_upper {c R : ℝ} (hR : 0 < R) (hc : 0 ≤ c) :
    (∫ x : ℝ, clip R (c / Real.sqrt 3 * x) ∂gaussianReal 0 1) ≤
      c * (2 * Transition.bound 0) := by
  have hi : Integrable (fun x : ℝ => |1 / Real.sqrt 3 * x|) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [Gaussian_absolute,Transition.bound,ite_eq_left rfl]; positivity)
  rw [← Gaussian_absolute,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    le_min (abs_nonneg _) hR.le) (hi.const_mul c) ?_
  filter_upwards with x
  change min |c / Real.sqrt 3 * x| R ≤ c * |1 / Real.sqrt 3 * x|
  apply (min_le_left _ _).trans
  rw [show c / Real.sqrt 3 * x = c * (1 / Real.sqrt 3 * x) by ring,
    abs_mul,abs_of_nonneg hc]

/-- Uniformity follows by applying the characteristic-function CLT on
a convergent subsequence of the lengths, without any lower bound on them. -/
theorem uniform_absolute {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (v : V n), energy v ≤ 1 → (∀ j, |v j| ≤ δ) →
      absoluteProjection v ≤ Real.sqrt (energy v) * (2 * Transition.bound 0) + ε := by
  by_contra! h
  let d := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N v he hv hbad using fun i => h (d i) (by unfold d; positivity)
  have hr (i) : Real.sqrt (energy (v i)) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using he i⟩⟩
  obtain ⟨c,hc,u,hu,htu⟩ := isCompact_Icc.tendsto_subseq hr
  have hnorm : Tendsto (fun i => Real.sqrt (energy (v (u i)))) atTop (𝓝 c) := htu
  have henergy : Tendsto (fun i => energy (v (u i))) atTop (𝓝 (c^2)) := by
    refine (hnorm.pow 2).congr' (Eventually.of_forall fun i => ?_)
    exact Real.sq_sqrt (by unfold energy; positivity)
  let R := 1/ε
  have hR : 0 < R := by unfold R; positivity
  have hlim := clipped hR (N := N ∘ u) (fun i => v (u i)) (hd.comp hu.tendsto_atTop)
    (Eventually.of_forall fun i => hv (u i)) henergy
  have hh := le_of_tendsto_of_tendsto
    ((hnorm.mul_const (2 * Transition.bound 0)).add_const ε)
    (hlim.add_const (1/(3*R))) (Eventually.of_forall fun i =>
      (hbad (u i)).le.trans (clip_upper hR _ (he (u i))))
  have heq : 1/(3*R) = ε/3 := by unfold R; field_simp
  linarith only [hh,gaussian_upper hR hc.1,heq,hε]

end Diagonal.Transition.ZeroRow

