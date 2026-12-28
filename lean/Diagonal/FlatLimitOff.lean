-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitLinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ} {P : LawOn n} {i j : Fin n} {B ρ : ℝ} {D : ℕ → Block n}

lemma tilt_lower {a : ℝ} (ha : 0 < a) (x : ℝ) :
    max 0 x - 1/a ≤ Real.exp (a*x)*x := by
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx]
    exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_left hx
      (Real.one_le_exp_iff.mpr (mul_nonneg ha.le hx)))
  rw [max_eq_left hx,zero_sub]
  have h₁ : - (a*x) ≤ Real.exp (-(a*x)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h₁
  rw [← neg_div,div_le_iff₀ ha]
  linarith only [h₁]

lemma tilt_positive (hs : Supported P) (hi : Interval P i) {c : ℝ} (hc : c < 1) :
    ∃ a : ℝ, 0 < a ∧ 0 < ∫ x, Real.exp (a*(x i-c))*(x i-c) ∂μ P := by
  let g := fun t : ℝ => max 0 (t-c)
  have hg : Continuous g := by unfold g; fun_prop
  have hi' : Integrable (fun x => g (x i)) (μ P) := hs.int (hg.comp (continuous_apply i))
  let I := ∫ x, g (x i) ∂μ P
  have hp : 0 < I := by
    unfold I
    rw [hi g hg,Direct.line_int]
    apply half_pos
    apply (integral_pos_iff_support_of_nonneg (fun t => le_max_left 0 (t-c))
      (show Integrable g Direct.vol from hg.continuousOn.integrableOn_Icc)).mpr
    have hsub : Ioo (max (-1) c) 1 ⊆ Function.support g := fun t ht =>
      (lt_max_of_lt_right (sub_pos.mpr ((le_max_right _ _).trans_lt ht.1))).ne'
    apply lt_of_lt_of_le _ (measure_mono hsub)
    have hmem : Ioo (max (-1) c) 1 ⊆ Direct.J := fun _ ht =>
      ⟨(le_max_left _ _).trans ht.1.le,ht.2.le⟩
    rw [Direct.vol,Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left hmem,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (by norm_num) hc))
  let a := 2/I
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  have ht : Integrable (fun x => Real.exp (a*(x i-c))*(x i-c)) (μ P) :=
    hs.int (by fun_prop)
  have h := integral_mono (hi'.sub' (integrable_const (1/a))) ht
    (fun x => tilt_lower ha (x i-c))
  rw [integral_sub hi' (integrable_const _),integral_const,probReal_univ,one_smul] at h
  have he : 1/a = I/2 := by unfold a; field_simp
  exact lt_of_lt_of_le (by rw [he]; exact sub_pos.mpr (half_lt_self hp)) h

def res (i j : Fin n) (c s : ℝ) : Lin n := s • (axis i - c • axis j)

lemma res_apply (x : V n) (c s : ℝ) : res i j c s x = s*(x i - c*x j) := rfl

lemma res_regression (hw : Weak D P) (hi : Interval P i) (hj : Interval P j)
    {c : ℝ} (hc : c = 3 * moment P i j) (s : ℝ) {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ x, q (x j)*res i j c s x ∂μ P) = 0 ∧
      (∫ x, Real.exp (res i j c s x)*q (x j) ∂μ P) =
      (∫ x, Real.exp (res i j c s x) ∂μ P) * (∫ x, q (x j) ∂μ P) := by
  apply regression hw hj _ _ _ hq
  · simp only [res_apply,integral_const_mul]
    rw [integral_sub (hw.supp.int (continuous_apply i))
      ((hw.supp.int (continuous_apply j)).const_mul c), integral_const_mul,hi.m1,hj.m1]
    ring
  · simp only [res_apply,mul_assoc,sub_mul,integral_const_mul]
    have hi' (a b : Fin n) : Integrable (fun x => x a*x b) (μ P) := hw.supp.int (by fun_prop)
    rw [integral_sub (hi' i j) ((hi' j j).const_mul _),integral_const_mul,hj.m2]
    unfold moment at hc
    rw [hc]
    ring

/-- A nonzero regression coefficient is incompatible with the reverse
regression. Tilting X so that the induced tilt on T is large would
force its tilted mean past the reverse regression bound. -/
lemma off_limit (h : Regime B ρ D) (hw : Weak D P) (hij : i ≠ j) :
    moment P i j = 0 := by
  let c := 3 * moment P i j
  have hc : |c| < 1 := pair_limit h hw hij
  have hi := interval_limit h hw i
  have hj := interval_limit h hw j
  by_contra hm
  have hc' : c ≠ 0 := mul_ne_zero (by norm_num) hm
  obtain ⟨a,ha,hp⟩ := tilt_positive hw.supp hj hc
  let q (t : ℝ) := Real.exp (a*(t-|c|))*(t-|c|)
  let p (t : ℝ) := Real.exp (a/c*t - a*|c|)
  have hq : Continuous q := by unfold q; fun_prop
  have hpc : Continuous p := by unfold p; fun_prop
  have hs := (res_regression hw hi hj (c := c) rfl (a/c) hq).2
  have hcj : c = 3 * moment P j i := by
    unfold c moment
    congr 1
    exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  have ht := (res_regression hw hj hi hcj 1 hpc).1
  have hE : 0 < ∫ x, Real.exp (res i j c (a/c) x) ∂μ P := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le)
      (hw.supp.int (Real.continuous_exp.comp (lin_cont _)))).mpr
    simp [Function.support,(Real.exp_pos _).ne']
  have hgt := (mul_pos hE hp)
  change 0 < (∫ x, Real.exp (res i j c (a/c) x) ∂μ P) * (∫ x, q (x j) ∂μ P) at hgt
  rw [← hs] at hgt
  have he (x : V n) : Real.exp (res i j c (a/c) x)*q (x j) = p (x i)*(x j-|c|) := by
    unfold p q
    rw [res_apply,← mul_assoc,← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [he] at hgt
  apply (not_le.mpr hgt)
  rw [← ht]
  refine integral_mono_ae (hw.supp.int (by have := hpc; fun_prop))
    (hw.supp.int (by have := lin_cont (res j i c 1); fun_prop)) ?_
  filter_upwards [hw.supp] with x hx
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [res_apply,one_mul]
  apply sub_le_sub_left
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

end Diagonal.FlatLimit
