-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsAssembly
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

/-- Integrable endpoint singularity for a direct L¹ path argument. -/
def kernel (x : ℝ) := 1 / Real.sqrt (1-|x|)

theorem kernel_mean : Eval (fun t => line t * kernel t) 2 := by
  let W := fun x : ℝ => 1 / Real.sqrt x
  let G := (Icc (0:ℝ) 1).indicator (fun t => W (1-t))
  have hw : (∫ x, G x) = 2 := by
    unfold G
    rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_sub_left W,
      sub_self,sub_zero]
    have he : (∫ t : ℝ in 0..1, W t) = ∫ t : ℝ in 0..1, t ^ (-(1/2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.rpow_neg ht.1.le,← Real.sqrt_eq_rpow]
      simp [W]
    rw [he,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2)))]
    norm_num
  have hn : (∫ x : ℝ, G (-x)) = 2 := (integral_neg_eq_self G volume).trans hw
  have hi := Integrable.of_integral_ne_zero (show (∫ x, G x) ≠ 0 by rw [hw]; norm_num)
  have hj := Integrable.of_integral_ne_zero (show (∫ x : ℝ, G (-x)) ≠ 0 by rw [hn]; norm_num)
  have he : (fun t => line t * kernel t) =ᵐ[volume] (fun t => (G t + G (-t))/2) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    simp only [line,kernel,G,indicator,mem_Icc,W]
    rcases lt_or_gt_of_ne ht with ht | ht
    · rw [abs_of_neg ht]
      split_ifs <;> first | grind | ring
    rw [abs_of_pos ht]
    split_ifs <;> first | grind | ring
  refine ⟨((hi.add hj).div_const 2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div, integral_add hi hj,hw,hn]
  norm_num

theorem kernel_nn (x : ℝ) : 0 ≤ kernel x := by unfold kernel; positivity

theorem kernel_ge (x : ℝ) (hx : |x| < 1) : 1 ≤ kernel x := by
  rw [kernel,one_le_div (Real.sqrt_pos.mpr (by linarith))]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [abs_nonneg x]⟩

theorem kernel_small (x : ℝ) (hx : |x| ≤ 1/2) : kernel x ≤ 2 := by
  rw [kernel, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1-|x| by linarith),Real.sqrt_nonneg (1-|x|)]

theorem kernel_sq (x : ℝ) (hx : |x| < 1) :
    kernel x ^ 2 = 1 / (1-|x|) := by
  rw [kernel,div_pow,one_pow,Real.sq_sqrt (by linarith)]



/-- Absolute continuity costs no more than the full curvature. -/
theorem ac_mass {I : Set ℝ} {V g : ℝ → ℝ} (hc : Curvature I V g)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    IntegrableOn (speed g) (Icc a b) ∧
    IntegrableOn (fun t => speed g t ^ 2) (Icc a b) ∧
    (∫ t in Icc a b, speed g t ^ 2) ≤
      derivWithin V (Ioi b) b - derivWithin V (Ioi a) a := by
  obtain ⟨hcv,hg,μ,hμ,hd,he⟩ := hc
  have hsub : Ioc a b ⊆ I := fun _ hx => hcv.1.ordConnected.out ha hb ⟨hx.1.le,hx.2⟩
  have heq : (fun t => speed g t ^ 2) =ᵐ[volume.restrict (Ioc a b)]
      (fun t => (μ.rnDeriv volume t).toReal) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) he] with t ht
    rw [speed,ht,Real.sq_sqrt ENNReal.toReal_nonneg]
  have hn := Measure.setLIntegral_rnDeriv_le (μ := μ) (ν := volume) (Ioc a b)
  have hf : μ (Ioc a b) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have he' := ae_restrict_of_ae (s := Ioc a b) (μ.rnDeriv_lt_top volume)
  have hm := (μ.measurable_rnDeriv volume).aemeasurable (μ := volume.restrict (Ioc a b))
  have hi : IntegrableOn (fun t => speed g t ^ 2) (Ioc a b) :=
    ((integrable_toReal_iff hm (he'.mono fun _ ht => ht.ne)).mpr (hn.trans_lt hf).ne).congr heq.symm
  have hi' : IntegrableOn (fun t => speed g t ^ 2) (Icc a b) :=
    by rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hi
  have hh : IntegrableOn (speed g) (Icc a b) := by
    refine (hi'.add (integrable_const (1:ℝ))).mono'
      ((show Measurable (speed g) from hg.sqrt).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (speed_nonneg _ _)]
    nlinarith [sq_nonneg (speed g t - 1)]
  refine ⟨hh,hi',?_⟩
  rw [integral_Icc_eq_integral_Ioc,integral_congr_ae heq,integral_toReal hm he',← hd a ha b hb hab]
  exact ENNReal.toReal_mono hf.ne hn

end Diagonal.Paths
