-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityBox
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

/-- Lemma 2.1 for the marginals, expressed using covariance. -/
def Scalar (κ : ℝ) : Prop :=
  ∀ {m : ℕ} (f : Density m), IsLaw f → OnCube f →
    ∀ i, κ * mean f i ^ 2 ≤ 1 - 3 * cov f i i

variable {B κ : ℝ}

theorem scalar_sum (h : Scalar κ) {f : Density n} (hf : IsLaw f) (hc : OnCube f) :
    κ * meanNorm f ^ 2 ≤ Z f := by
  unfold meanNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h f hf hc i
  simpa [Finset.sum_sub_distrib, ← Finset.mul_sum, Z, Matrix.trace] using hs

theorem z_mean (B : ℝ) (f : Density n) :
    z B f = Z f + (B - 3) * meanNorm f ^ 2 := by
  rw [z_eq, meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem z_le (h : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    {f : Density n} (hf : IsLaw f) (hc : OnCube f) :
    z B f ≤ (1 + (B - 3) / κ) * Z f := by
  rw [z_mean, add_mul, one_mul, add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ hk]
  linarith only [mul_le_mul_of_nonneg_left (scalar_sum h hf hc)
    (show 0 ≤ B - 3 by linarith)]

theorem mean_sq_le_z (h : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    {f : Density n} (hf : IsLaw f) (hc : OnCube f) : meanNorm f ^ 2 ≤ z B f := by
  rw [z_mean]
  nlinarith [scalar_sum h hf hc, sq_nonneg (meanNorm f)]

theorem z_nonneg (h : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    {f : Density n} (hf : IsLaw f) (hc : OnCube f) : 0 ≤ z B f :=
  (sq_nonneg _).trans (mean_sq_le_z h hk hb hf hc)

theorem second_lower (h : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    {f : Density n} (hf : IsLaw f) (hc : OnCube f) (i : Fin n) :
    1 - z B f ≤ 3 * second f i := by
  have hi : ∀ j, 0 ≤ zi B f j := by
    intro j
    unfold zi
    nlinarith [h f hf hc j, sq_nonneg (mean f j)]
  have hh : zi B f i ≤ z B f :=
    Finset.single_le_sum (f := zi B f) (fun j _ => hi j) (Finset.mem_univ i)
  rw [zi_eq hf hc] at hh
  nlinarith [sq_nonneg (mean f i)]

theorem abs_le_meanNorm (f : Density n) (i : Fin n) : |mean f i| ≤ meanNorm f := by
  rw [meanNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => mean f j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

namespace Box
variable (P : Box n)

theorem second_compare {f : Density n} (hf : IsLaw f) (hc : OnCube f)
    (hp : 0 < P.mass f) (hq : 1 - P.loss ≤ P.mass f) (i : Fin n) :
    second f i ≤ second (P.inner f) i + 4 * P.loss := by
  let g := P.inner f
  have hg : IsLaw g := P.inner_law hf hp
  have ho : OnCube g := P.inner_onCube _
  have he : (∫ x in P.regionᶜ, x i ^ 2 * f x) ≤ P.loss := by
    have h1 : (∫ x in P.regionᶜ, f x) ≤ P.loss := by
      have ht := integral_add_compl P.region_meas hf.integrable
      rw [hf.mass] at ht
      unfold mass at hq
      linarith only [ht, hq]
    refine le_trans (integral_mono (moment_int hf hc i 2).integrableOn
      hf.integrable.integrableOn ?_) h1
    intro x
    by_cases hx : x ∈ Q n
    · refine mul_le_of_le_one_left (hf.nonneg _) ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hx i)
    simp [hc _ hx]
  have ht : (∫ y, (P.T y i)^2 * g y) ≤ second g i + 3 * P.loss := by
    have hb := (moment_int hg ho i 2).add (hg.integrable.const_mul (3 * P.loss))
    refine le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hg.nonneg y)) hb ?_) ?_
    · filter_upwards with y
      simp only [Pi.add_apply]
      by_cases hy : y ∈ Q n
      · have h1 : |P.T y i| ≤ P.l i + |y i| := by
          refine le_trans (abs_add_le _ _) (add_le_add (P.le i) ?_)
          rw [abs_mul, abs_of_pos (sub_pos.mpr (P.lt i))]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [P.l_nonneg i])
        have h2 : (P.T y i)^2 ≤ y i ^ 2 + 3 * P.loss := by
          have hh := pow_le_pow_left₀ (abs_nonneg _) h1 2
          nlinarith [sq_abs (P.T y i), sq_abs (y i), P.l_nonneg i, P.lt i, P.l_le i, hy i]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right h2 (hg.nonneg _)
      simp [ho y hy]
    simp only [Pi.add_apply, integral_add (moment_int hg ho i 2) (hg.integrable.const_mul _),
      integral_const_mul, hg.mass, mul_one, second, le_refl]
  unfold second
  rw [← integral_add_compl P.region_meas (moment_int hf hc i 2),
    P.integral_inner f (fun x => x i ^ 2) hp]
  have ha : 0 ≤ ∫ y, (P.T y i)^2 * g y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hg.nonneg _)
  have hq' := mul_le_of_le_one_left ha (P.mass_le hf)
  change P.mass f * (∫ y, (P.T y i)^2 * g y) + _ ≤ second g i + 4 * P.loss
  linarith only [he, ht, hq']


/-- Explicit budget for the endpoint correction. The factor 16 is a
convenient upper bound for the change of the centroid per unit lost. -/
theorem transfer_z {f : Density n} {t gap : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (h : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hz : z B f ≤ t^2)
    (hl : P.loss ≤ t) (hq : 1 - P.loss ≤ P.mass f)
    (hm : meanNorm (P.inner f) ≤ meanNorm f + 16 * P.loss)
    (hr : P.removedScore f ≤ (2 - gap) * P.loss)
    (hg : (238 + 288 * B) * t ≤ gap / 2) :
    P.mass f * z B (P.inner f) + gap / 2 * P.loss ≤ z B f := by
  have hp : 0 < P.mass f := by linarith
  have hq1 := P.mass_le hf
  have hq0 : 1 - t ≤ P.mass f := by linarith
  have hl0 := P.loss_nonneg
  have h0 : 0 ≤ meanNorm f := Real.sqrt_nonneg _
  have h1 : meanNorm f ≤ t := by nlinarith [mean_sq_le_z h hk hb hf hc]
  have h2 : meanNorm (P.inner f) ≤ 17 * t := by linarith
  have hd : ∀ i, P.delta (P.inner f) i ≤ (-2 + 12*(17*t)) * P.l i := by
    intro i
    refine P.delta_le i (by linarith) ((abs_le_meanNorm _ _).trans h2) ?_
    nlinarith [second_lower h hk hb hf hc i, P.second_compare hf hc hp hq i]
  have hd1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [← Finset.mul_sum] at hd1
  have hd2 : P.mass f * (∑ i, P.delta (P.inner f) i) ≤ (-2 + 238*t) * P.loss := by
    refine le_trans (mul_le_mul_of_nonneg_left hd1 hp.le) ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl0
    nlinarith
  have hm2 : P.mass f * meanNorm (P.inner f)^2 - meanNorm f ^ 2 ≤ 288*t*P.loss := by
    have hm0 : 0 ≤ meanNorm (P.inner f) := Real.sqrt_nonneg _
    have h3 := mul_le_of_le_one_left (sq_nonneg (meanNorm (P.inner f))) hq1
    have h4 := mul_le_mul_of_nonneg_right
      (show meanNorm (P.inner f) - meanNorm f ≤ 16 * P.loss by linarith)
      (add_nonneg hm0 h0)
    have h5 := mul_le_mul_of_nonneg_left (show meanNorm (P.inner f) + meanNorm f ≤ 18 * t
      by linarith) (show 0 ≤ 16 * P.loss by positivity)
    linarith only [h3, h4, h5]
  have ha := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ B by linarith)
  rw [score_z hf hc, score_z (P.inner_law hf hp) (P.inner_onCube _), P.score_split hf hc hp]
  linarith only [ha, hd2, hr, mul_le_mul_of_nonneg_right hg hl0]

end Box
end Affinity
end Diagonal

