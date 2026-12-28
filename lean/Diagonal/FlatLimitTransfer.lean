-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitSelect

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

namespace Select

variable {N k m : ℕ} (S : Select N k m) {f : Density N} {B ρ : ℝ}

lemma mean_eq (hf : IsLaw f) (i : Fin k) :
    mean (S.profile f) i = mean f (S.pick i) := by
  exact (S.push (g := fun x => x i) (measurable_pi_apply i) hf.upper.measurable
    (LogConcaveEntropy278.Affine.integrable_coord hf.asLogLaw.law hf.asLogLaw.moments _)).symm

lemma cov_eq (hf : IsLaw f) (i j : Fin k) :
    cov (S.profile f) i j = cov f (S.pick i) (S.pick j) := by
  simp only [cov,Matrix.of_apply,Pi.sub_apply,S.mean_eq hf]
  exact (S.push (g := fun x => (x i - mean f (S.pick i))*(x j - mean f (S.pick j)))
    (by fun_prop) hf.upper.measurable (LogConcaveEntropy278.Affine.integrable_shifted_mul
      hf.asLogLaw.law hf.asLogLaw.moments (mean f) _ _)).symm

lemma pair (hf : IsLaw f) (hp : Pair f ρ) : Pair (S.profile f) ρ := by
  intro i j hij
  simp only [S.cov_eq hf]
  exact hp _ _ (S.inj.ne hij)

lemma z_le (hB : 4 ≤ B) (hf : IsLaw f) (ho : OnCube f) :
    z B (S.profile f) ≤ z B f := by
  have hi (i : Fin k) : zi B (S.profile f) i = zi B f (S.pick i) := by
    simp only [zi,S.mean_eq hf,S.cov_eq hf]
  unfold z
  simp_rw [hi]
  rw [← Finset.sum_image (f := zi B f) S.inj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => (zi_bounds OneDim.scalar one_pos hB hf ho i).1

lemma cube_profile : S.profile (cube N) = cube k := by
  funext x
  simp only [profile,S.cube_eq,integral_const_mul,cube_mass,mul_one]

/-- A pointwise majorant of the selected profile controls every
nonnegative bounded test depending only on the selected coordinates. -/
lemma test {a : ℝ} (hf : BoxFunction f)
    (hd : ∀ x, S.profile f x ≤ a * cube k x)
    (W : Density N)
    (hw : ∀ x y, (∀ i, x (S.pick i) = y (S.pick i)) → W x = W y)
    (hm : Measurable W) (hb : ∀ x ∈ Q N, 0 ≤ W x ∧ W x ≤ 2) :
    (∫ x, W x * f x) ≤ a * ∫ x, W x * cube N x := by
  let U : V k → ℝ := fun x => min 2 (max 0 (W (S.join (x,0))))
  have hn (x) : 0 ≤ U x := le_min (by norm_num) (le_max_left _ _)
  have hu : Measurable U := measurable_const.min (measurable_const.max
    (hm.comp (S.cont.comp (continuous_id.prodMk continuous_const)).measurable))
  have hi {n : ℕ} {p : Density n} (hp : Integrable p)
      (q : V n → V k) (hq : Continuous q) :
      Integrable (fun x => U (q x)*p x) := by
    refine (hp.norm.const_mul 2).mono'
      ((hu.comp hq.measurable).aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  have he {p : Density N} (hp : BoxFunction p) :
      (∫ x, W x * p x) = ∫ x, U x * S.profile p x := by
    refine Eq.trans ?_ (S.push hu hp.meas
      (hi hp.int _ (continuous_pi fun _ => continuous_apply _)))
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Q N
    · have hh : W (S.join ((fun i => x (S.pick i)),0)) = W x :=
        hw _ _ (fun j => S.at_pick _ _ _)
      simp only [U,hh,max_eq_right (hb x hx).1,min_eq_right (hb x hx).2]
    rw [hp.off x hx,mul_zero,mul_zero]
  rw [he hf,he (box_of_law (cube_isLaw N) cube_off_Q),S.cube_profile,← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun x =>
    mul_nonneg (hn x) (integral_nonneg fun _ => hf.nn _))
    ((hi (cube_integrable k) id continuous_id).const_mul a)
  filter_upwards with x
  change U x * S.profile f x ≤ a * (U x * cube k x)
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (hd x) (hn x)

end Select
end Diagonal.FlatLimit
