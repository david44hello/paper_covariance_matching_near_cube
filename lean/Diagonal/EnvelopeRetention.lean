-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeUnion
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {M : GaussianModel} {B : ∀ n, Blocks n M.k} {b : ℝ}

private theorem covariance_entry {K : Set (V n)} (hk : Body K) (hc : Centered (uniform K))
    (i j : Fin n) :
    (∫ x, uniform K x * (3 * x i * x j - (1 : Sq n) i j)) =
    ((3 : ℝ) • cov (uniform K) - 1) i j := by
  have hi : Integrable (fun x => x i * x j * uniform K x) := by
    have h : IntegrableOn (fun x : V n => x i * x j * (volume.real K)⁻¹) K :=
      (by fun_prop : Continuous (fun x : V n => x i * x j * (volume.real K)⁻¹)).continuousOn.integrableOn_compact hk.1
    convert! h.integrable_indicator hk.1.measurableSet using 1
    funext x
    by_cases hx : x ∈ K <;> simp [uniform,hx]
  have he (x : V n) : uniform K x * (3*x i*x j - (1 : Sq n) i j) =
      3 * (x i*x j*uniform K x) - (1 : Sq n) i j * uniform K x := by ring
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) (hk.isLaw.integrable.const_mul _),
    integral_const_mul, integral_const_mul, hk.isLaw.mass, mul_one]
  have hm : mean (uniform K) = 0 := hc
  simp [cov, hm]

private theorem retained_density {K : Set (V n)} (hk : Body K) (hs : K ⊆ Q n)
    (x : V n) : K.indicator (cube n) x = (1 - tv (uniform K) (cube n)) * uniform K x := by
  let c := volume.real K / volume.real (Q n)
  have h (x : V n) : K.indicator (cube n) x = c * uniform K x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, cube, uniform, indicator_of_mem (hs hx),
        uniform, indicator_of_mem hx]
      have hp := hk.volume_pos
      unfold c
      field_simp
    · simp [hx,uniform]
  have hm : (∫ x in K, cube n x) = c := by
    rw [← integral_indicator hk.1.measurableSet]
    simp_rw [h]
    rw [integral_const_mul, hk.isLaw.mass, mul_one]
  have ht := integral_add_compl hk.1.measurableSet (cube_isLaw n).integrable
  rw [hm, (cube_isLaw n).mass] at ht
  rw [h, tv_cut hk hs, show 1 - (∫ x in Kᶜ, cube n x) = c by linarith]

theorem deleted_moment {K : Set (V n)} (hk : SymmetricBody K) (hs : K ⊆ Q n)
    (i j : Fin n) :
    (∫ x in Kᶜ, cube n x * (3*x i*x j - (1 : Sq n) i j)) =
      -(1 - tv (uniform K) (cube n)) * ((3 : ℝ) • cov (uniform K) - 1) i j := by
  let g (x : V n) := 3*x i*x j - (1 : Sq n) i j
  have hi := cube_test (g := g) (by unfold g; fun_prop)
  have hz : (∫ x, cube n x * g x) = 0 := by
    have he := covariance_entry (Q_body n) (cube_centered n) i j
    change (∫ x, cube n x * g x) = ((3 : ℝ) • cov (cube n) - 1) i j at he
    rw [he, cube_cov]
    simp [diagonal_apply, Matrix.one_apply]
  have h := integral_add_compl hk.1.1.measurableSet hi
  rw [hz, ← integral_indicator hk.1.1.measurableSet] at h
  simp_rw [Set.indicator_mul_left, retained_density hk.1 hs, mul_assoc] at h
  rw [integral_const_mul] at h
  change (1 - tv (uniform K) (cube n)) *
    (∫ x, uniform K x * (3*x i*x j - (1 : Sq n) i j)) + _ = 0 at h
  rw [covariance_entry hk.1 (sym_center hk)] at h
  change (∫ x in Kᶜ, cube n x * g x) = _
  linarith

namespace Cuts

variable (X : Cuts b M B)

def joint (n : ℕ) : Sq n := Matrix.of fun i j =>
  Real.sqrt n * ∫ x in (X.K n)ᶜ, cube n x * (3*x i*x j - (1 : Sq n) i j)

/-- Only the weighted error of counting intersections more than once. -/
def MomentOverlap : Prop :=
  Tendsto (fun n => ‖X.joint n - ∑ j, X.omitted n j‖) atTop (𝓝 0)

theorem joint_identity : ∀ᶠ n in atTop,
    X.joint n = -(1 - tv (X.laws n) (cube n)) •
      (Real.sqrt n • ((3 : ℝ) • cov (X.laws n) - 1)) := by
  filter_upwards [X.bodies] with n hn
  ext i j
  simp only [joint, of_apply, Matrix.smul_apply, smul_eq_mul, laws,
    deleted_moment hn (fun _ hx => hx.1)]
  ring

variable {X}

theorem additivity (hb : 0 < b) (ht : X.TailEstimate)
    (hc : X.Spectral) (ho : X.MomentOverlap) : X.Additivity := by
  let p (n : ℕ) := tv (X.laws n) (cube n)
  let a (n : ℕ) := Real.sqrt n • ((3 : ℝ) • cov (X.laws n) - 1)
  let S (n : ℕ) := ∑ j, X.omitted n j
  let c := ∑ j, (2 * b * X.l j + 1)
  have hS : ∀ᶠ n in atTop, ‖S n‖ ≤ c := by
    filter_upwards [eventually_all.mpr (fun j => hc j 1 one_pos)] with n h
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)
  have hp : Tendsto p atTop (𝓝 0) := (rate_transfer hb (cube_ratio ht)).2.1
  have hr : Tendsto (fun n => 1 - p n) atTop (𝓝 1) := by simpa using hp.const_sub 1
  have hl : Tendsto (fun n => (‖X.joint n - S n‖ + p n * c) / (1 - p n)) atTop (𝓝 0) := by
    simpa [S, Pi.div_def] using (ho.add (hp.mul_const c)).div hr one_ne_zero
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hl
  filter_upwards [hS, X.joint_identity, hr.eventually (lt_mem_nhds zero_lt_one)] with n hn he hpos
  have hp' : 0 ≤ p n := tv_nonneg _ _
  change ‖a n + S n‖ ≤ _
  rw [le_div_iff₀ hpos, mul_comm, ← Real.norm_of_nonneg hpos.le, ← norm_smul]
  have hid : (1 - p n) • (a n + S n) = -(X.joint n - S n) - p n • S n := by
    change X.joint n = -(1 - p n) • a n at he
    rw [he, neg_smul, smul_add, sub_smul, sub_smul, one_smul, one_smul]
    abel
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hp')

end Cuts
end Envelope
end Diagonal

