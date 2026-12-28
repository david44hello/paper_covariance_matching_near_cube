-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeSim
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

theorem frob_remainder (A : Sq n) (u : V n) (h : u ⬝ᵥ u = 1) (a : ℝ) :
    ‖A - a • vecMulVec u u‖ ^ 2 =
      ‖A‖ ^ 2 + a ^ 2 - 2 * a * (u ⬝ᵥ (A *ᵥ u)) := by
  have hh : ∑ i, u i ^ 2 = 1 := by simpa [dotProduct, pow_two] using h
  have hw : a ^ 2 = ∑ i, ∑ j, (a * (u i * u j)) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, hh, mul_one]
    rw [hh, mul_one]
  rw [frob_sq, frob_sq, hw]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mulVec,
    dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Saturation of the Frobenius bound by a single direction forces
closeness to the corresponding rank-one matrix, also for a = 0. -/
theorem rank_one_limit {A : Matrices} {u : ∀ n, V n} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ᶠ n in atTop, u n ⬝ᵥ u n = 1)
    (hproj : Tendsto (fun n => u n ⬝ᵥ (A n *ᵥ u n)) atTop (𝓝 a))
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ‖A n‖ ≤ a + δ) :
    Tendsto (fun n => ‖A n - a • vecMulVec (u n) (u n)‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : Tendsto (fun t : ℝ => (a+t)^2 + a^2 - 2*a*(a-t)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (a+t)^2 + a^2 - 2*a*(a-t)) := by fun_prop
    have ht := h.continuousWithinAt (x := 0) (s := Ioi 0)
    simpa only [ContinuousWithinAt, show (a+(0:ℝ))^2 + a^2 - 2*a*(a-0) = 0 by ring] using ht
  obtain ⟨δ,hδ,hsmall⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (he.eventually (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity)))).exists
  change 0 < δ at hδ
  filter_upwards [hu,hf δ hδ,hproj.eventually (lt_mem_nhds (sub_lt_self a hδ))] with n hn hf' hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  suffices ht : ‖A n - a • vecMulVec (u n) (u n)‖^2 < ε^2 from
    lt_of_not_ge fun h => ht.not_ge (pow_le_pow_left₀ hε.le h 2)
  rw [frob_remainder _ _ hn]
  exact lt_of_le_of_lt (sub_le_sub (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) hf' 2) le_rfl)
    (mul_le_mul_of_nonneg_left hp.le (by positivity))) hsmall

namespace Cuts

variable (X : Cuts b M B)
def u (n : ℕ) := axes (B n) X.O
def cap (n : ℕ) (j : Fin M.k) := {x : V n | X.s n j < |X.u n j ⬝ᵥ x|}

/-- The deleted second moment of one pair, on the scale of the expansion. -/
def omitted (n : ℕ) (j : Fin M.k) : Sq n :=
  Matrix.of fun i l => Real.sqrt n * ∫ x in X.cap n j,
    cube n x * (3 * x i * x l - (1 : Sq n) i l)

def AlongNormals : Prop :=
  ∀ j, Tendsto (fun n => X.u n j ⬝ᵥ (X.omitted n j *ᵥ X.u n j)) atTop (𝓝 (2 * b * X.l j))

def Spectral : Prop :=
  ∀ j, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ‖X.omitted n j‖ ≤ 2 * b * X.l j + δ

/-- Errors from intersections of pairs and division by retained volume. -/
def Additivity : Prop :=
  Tendsto (fun n : ℕ => ‖Real.sqrt n • ((3 : ℝ) • cov (X.laws n) - 1) +
    ∑ j, X.omitted n j‖) atTop (𝓝 0)

theorem decompose (n : ℕ) :
    (2 * b) • (B n).lift M.C =
      ∑ j, (2 * b * X.l j) • vecMulVec (X.u n j) (X.u n j) := by
  have hc : M.C = X.O * diagonal X.l * X.Oᵀ := by
    rw [← X.eig, Matrix.mul_assoc, X.left, Matrix.mul_one]
  have he : (B n).lift M.C = ((B n).U * X.O) * diagonal X.l * ((B n).U * X.O)ᵀ := by
    rw [Blocks.lift,hc,transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [he]
  unfold u axes
  generalize (B n).U * X.O = P
  ext i l
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, vecMulVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable {X}

theorem moment_approx (hb : 0 < b) (hp : X.AlongNormals) (hc : X.Spectral) :
    Tendsto (fun n => ‖(2 * b) • (B n).lift M.C - ∑ j, X.omitted n j‖) atTop (𝓝 0) := by
  let E := fun (n : ℕ) (j : Fin M.k) => X.omitted n j -
    (2 * b * X.l j) • vecMulVec (X.u n j) (X.u n j)
  have he (j : Fin M.k) : Tendsto (fun n => ‖E n j‖) atTop (𝓝 0) :=
    rank_one_limit (u := fun n => X.u n j) (A := fun n => X.omitted n j)
      (mul_nonneg (by positivity) (X.nonneg j))
      ((eventually_nonempty X.exactB).mono fun _ h => axes_unit h X.right j) (hp j) (hc j)
  have hsum : Tendsto (fun n => ∑ j, ‖E n j‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ => he j
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  rw [X.decompose, norm_sub_rev, ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

theorem coordinates (hb : 0 < b) (ht : X.TailEstimate)
    (hp : X.AlongNormals) (hc : X.Spectral) (ha : X.Additivity) :
    Approx b X.laws identityFrame (fun n => (B n).lift M.C) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [identity_ref] using (rate_transfer hb (cube_ratio ht)).2.1
  · filter_upwards [eventually_nonempty X.exactB] with n hn
    have hl := Blocks.lifted hn M.psd
    exact ⟨hl.1, hl.2.trans_le M.tr.le⟩
  · have h := ha.add (moment_approx hb hp hc)
    rw [zero_add] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [identity_cov, ← Real.norm_of_nonneg (Real.sqrt_nonneg n), ← norm_smul, smul_add,
      smul_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_div_cancel₀ _ (by positivity : Real.sqrt n ≠ 0)]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1
    abel

end Cuts
end Envelope
end Diagonal

