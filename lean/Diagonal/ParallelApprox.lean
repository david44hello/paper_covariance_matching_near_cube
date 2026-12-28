-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelCumul

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

/-! Normalized hat kernels with centers restricted to the interval where
their entire supports lie in the second-coordinate support. -/

abbrev J := Icc (-1:ℝ) 1
abbrev vol := (volume : Measure ℝ).restrict J
scoped instance : IsFiniteMeasure vol := by unfold vol J; infer_instance

def normK (h : ℝ) := (1-h)/(2*massK h)
def K (h y x : ℝ) := normK h * k h (y-(1-h)*x)
def smooth (f : ℝ → ℝ) (h y : ℝ) := ∫ x, f x * K h y x ∂vol

variable {h : ℝ}

lemma K_one (hh : 0 < h) (hh' : h < 1) (y : ℝ) : (∫ x, K h y x) = 1 := by
  have hs := sub_pos.mpr hh'
  have hm := mass_pos hh
  let g := fun t => k h (t + -y)
  have he := Measure.integral_comp_mul_left g (1-h)
  rw [abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at he
  have hx : K h y = fun t => normK h * g ((1-h)*t) := by
    ext t
    unfold K g k
    rw [← sub_eq_add_neg,abs_sub_comm]
  have hg : (∫ t, g t) = 2*massK h := by
    unfold g massK
    rw [integral_add_right_eq_self]; ring
  rw [hx,integral_const_mul,he,hg,normK]
  field_simp

lemma K_nn (hh : 0 < h) (hh' : h < 1) (y x) : 0 ≤ K h y x :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hh'.le) (mul_pos (by norm_num) (mass_pos hh)).le)
    (k_bounds hh _).1

lemma K_close {x y : ℝ} (hh : 0 < h) (hh' : h < 1) (hy : |y|+2*h < 1)
    (hx : K h y x ≠ 0) : x ∈ J ∧ |x-y| ≤ 2*h := by
  have ht : |y-(1-h)*x| < h := by
    by_contra! hn
    exact hx (by rw [K,k,max_eq_left (sub_nonpos.mpr hn),mul_zero])
  have ha : |x| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hh')
    have hs := abs_sub_abs_le_abs_sub ((1-h)*x) y
    rw [abs_mul,abs_of_pos (sub_pos.mpr hh'),abs_sub_comm] at hs
    linarith
  have hb := abs_sub_le x ((1-h)*x) y
  rw [show x-(1-h)*x=h*x by ring,abs_mul,abs_of_pos hh,abs_sub_comm ((1-h)*x) y] at hb
  exact ⟨abs_le.mp ha,by linarith [mul_le_of_le_one_right hh.le ha]⟩

lemma smooth_bound {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ J, |f x| ≤ B) (hh : 0 < h) (hh' : h < 1) (y : ℝ) :
    |smooth f h y| ≤ B := by
  have hi : Integrable (K h y) := integrable_of_integral_eq_one (K_one hh hh' y)
  have hu : Integrable (fun x => f x * K h y x) vol :=
    (show Continuous (fun x => f x * K h y x) by unfold K k; fun_prop).continuousOn.integrableOn_Icc
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae hu.abs ((hi.integrableOn (s := J)).const_mul B) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [abs_mul,abs_of_nonneg (K_nn hh hh' _ _)]
    exact mul_le_mul_of_nonneg_right (hb x hx) (K_nn hh hh' _ _)
  rw [integral_const_mul]
  have ht := setIntegral_le_integral (s := J) hi (.of_forall (K_nn hh hh' y))
  rw [K_one hh hh' y] at ht
  exact mul_le_of_le_one_right hB ht

lemma smooth_lim {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ} (hy : |y| < 1) :
    Tendsto (fun h => smooth f h y) (𝓝[>] 0) (𝓝 (f y)) := by
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := y)) (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,hz.eventually (gt_mem_nhds (half_pos hδ)),
    hz.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hy)))] with h hh ha hb
  have hp : 0 < h := hh
  have h1 : h < 1 := by linarith [abs_nonneg y]
  have hc : |y|+2*h < 1 := by linarith
  have hi : Integrable (K h y) := integrable_of_integral_eq_one (K_one hp h1 y)
  have hm : (∫ x, K h y x ∂vol) = 1 := by
    rw [← K_one hp h1 y,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : K h y x = 0
    · simp [indicator,hx]
    exact indicator_of_mem (K_close hp h1 hc hx).1 _
  have hu : Integrable (fun x => f x*K h y x) vol :=
    (show Continuous (fun x => f x*K h y x) by unfold K k; fun_prop).continuousOn.integrableOn_Icc
  rw [Real.dist_eq,smooth,show f y = ∫ x, f y*K h y x ∂vol by rw [integral_const_mul,hm,mul_one],
    ← integral_sub hu (hi.integrableOn.const_mul _)]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((hu.sub' (hi.integrableOn.const_mul (f y))).abs)
    ((hi.integrableOn (s := J)).const_mul (ε/2)) ?_).trans_eq ?_)
  · intro x
    by_cases hx : K h y x = 0
    · simp [hx]
    change |f x * K h y x - f y * K h y x| ≤ ε/2 * K h y x
    rw [← sub_mul,abs_mul,abs_of_nonneg (K_nn hp h1 _ _)]
    have hd' := hd (x := x) (by rw [Real.dist_eq]; linarith [(K_close hp h1 hc hx).2])
    rw [Real.dist_eq] at hd'
    exact mul_le_mul_of_nonneg_right hd'.le (K_nn hp h1 _ _)
  rw [integral_const_mul,hm,mul_one]

end Direct
end Diagonal.Parallel
