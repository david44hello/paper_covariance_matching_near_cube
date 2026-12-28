-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingFrames

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open ProbabilityTheory

theorem sinc_error {t : ℝ} (ht : |t| ≤ 1) :
    |Real.sinc t - Real.exp (-(t^2)/6)| ≤ (t^2)^2 := by
  by_cases h : t = 0
  · simp [h]
  have hs : |Real.sinc t - (1 - t^2/6)| ≤ (t^2)^2/100 := by
    rw [Real.sinc_of_ne_zero h,div_sub' h,abs_div,div_le_iff₀ (abs_pos.mpr h)]
    convert Real.sin_bound ht using 1
    · congr 2
      ring
    · rw [show |t|^5 = (|t|^2)^2*|t| by ring,sq_abs]
      ring
  have he := Real.exp_bound (x := -(t^2)/6) (by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 6)]
    nlinarith [sq_abs t,abs_nonneg t]) (by decide : 0 < 2)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [show 1 - t^2/6 = 1 + -(t^2)/6 by ring] at hs
  refine (abs_sub_le _ (1 + -(t^2)/6) _).trans ?_
  rw [abs_sub_comm _ (Real.exp _)]
  nlinarith [sq_nonneg (t^2)]

theorem scalar_integral (t : ℝ) :
    (∫ x, Complex.exp (↑(x*t) * Complex.I) * (Linear.box x : ℂ)) = Real.sinc t := by
  let g := fun x : ℝ => Complex.exp (↑(x*t) * Complex.I)
  have he : (fun x => g x * (Linear.box x : ℂ)) =
      (Icc (-1:ℝ) 1).indicator (fun x => g x * (1/2:ℂ)) := by
    ext x
    by_cases h : x ∈ Icc (-1:ℝ) 1 <;> simp [Linear.box,h]
  change (∫ x, g x * (Linear.box x : ℂ)) = _
  rw [he, integral_indicator measurableSet_Icc, integral_mul_const,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases h : t = 0
  · simp [g,h]; norm_num
  have hh (x : ℝ) : g x = (Real.cos (x*t) : ℂ) + (Real.sin (x*t) : ℂ) * Complex.I := by
    unfold g
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  simp_rw [hh]
  rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous
      (fun x : ℝ => (Real.cos (x*t) : ℂ))).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous
      (fun x : ℝ => (Real.sin (x*t) : ℂ) * Complex.I)).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_comp_mul_right Real.cos h, intervalIntegral.integral_comp_mul_right Real.sin h,
    integral_sin,integral_cos, Real.sinc_of_ne_zero h]
  simp [div_eq_mul_inv]
  ring

def μ (n : ℕ) : ProbabilityMeasure (V n) :=
  ⟨(volume (Q n))⁻¹ • volume.restrict (Q n), by
    have hp := (Q_body n).volume_pos
    rw [isProbabilityMeasure_iff]
    change (volume (Q n))⁻¹ * volume.restrict (Q n) Set.univ = 1
    rw [Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hp).1.ne'
      (ENNReal.toReal_pos_iff.mp hp).2.ne⟩

theorem int_μ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V n → E) :
    (∫ x, f x ∂(μ n : Measure (V n))) = ∫ x, cube n x • f x := by
  have he : (fun x => cube n x • f x) =
      (Q n).indicator (fun x => (volume.real (Q n))⁻¹ • f x) := by
    ext x
    by_cases h : x ∈ Q n <;> simp [cube,uniform,h]
  rw [he, integral_indicator (Q_body n).1.measurableSet, integral_smul,μ,
    ProbabilityMeasure.coe_mk,integral_smul_measure,Measure.real,ENNReal.toReal_inv]

def proj (v : V n) : ProbabilityMeasure ℝ := (μ n).map (fun x => v ⬝ᵥ x)
def gauss (c : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal 0 1).toProbabilityMeasure.map (fun x => c / Real.sqrt 3 * x)

theorem char_proj (v : V n) (t : ℝ) :
    charFun (proj v : Measure ℝ) t = ↑(∏ i, Real.sinc (v i * t)) := by
  rw [proj,ProbabilityMeasure.toMeasure_map,charFun_apply_real, integral_map
    (by apply Measurable.aemeasurable; unfold dotProduct; fun_prop) (by fun_prop),int_μ]
  let f := fun (i : Fin n) (x : ℝ) => Complex.exp (↑(x*(v i*t)) * Complex.I) * (Linear.box x : ℂ)
  have he (x : V n) :
      cube n x • Complex.exp ((t:ℂ) * ↑(v ⬝ᵥ x) * Complex.I) = ∏ i, f i (x i) := by
    simp only [f,Finset.prod_mul_distrib,← Complex.exp_sum,← Complex.ofReal_prod,Linear.box_prod,
      Complex.real_smul,mul_comm (cube n x : ℂ),dotProduct,Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod f,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => scalar_integral _

theorem char_gauss (c t : ℝ) :
    charFun (gauss c : Measure ℝ) t = ↑(Real.exp (-(c^2*t^2)/6)) := by
  rw [gauss,ProbabilityMeasure.toMeasure_map,charFun_map_mul]
  change charFun (gaussianReal 0 1) _ = _
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  have he : (↑(Real.sqrt 3):ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  push_cast
  rw [mul_pow,div_pow,he]
  ring

def energy (v : V n) := ∑ i, v i ^ 2

theorem char_error (v : V n) (t d : ℝ) (hd : ∀ i, |v i| ≤ d) (hdt : d * |t| ≤ 1) :
    |(∏ i, Real.sinc (v i * t)) - Real.exp (-(energy v * t^2)/6)| ≤
      (d*|t|)^2 * (energy v * t^2) := by
  have he : energy v * t^2 = ∑ i, (v i*t)^2 := by simp [energy,mul_pow,Finset.sum_mul]
  rw [he,← Finset.sum_neg_distrib,Finset.sum_div,Real.exp_sum]
  have hl (i) : |v i*t| ≤ d*|t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
  have h := prod_diff Finset.univ (fun i => Real.sinc (v i * t))
    (fun i => Real.exp (-((v i*t)^2)/6)) (fun _ => 1)
    (fun i => (d*|t|)^2 * (v i*t)^2) (fun _ => by positivity)
    (fun i => Real.abs_sinc_le_one _) (fun i => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v i*t)]))
    (fun i => by
      rw [one_mul]
      refine (sinc_error ((hl i).trans hdt)).trans ?_
      rw [sq ((v i*t)^2)]
      exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hl i) 2)) (sq_nonneg _))
  simpa only [Finset.prod_const_one,one_mul,Finset.mul_sum] using h

theorem central_limit {N : Dims} (v : ∀ i, V (N i)) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hv : ∀ᶠ i in atTop, ∀ j, |v i j| ≤ d i)
    {c : ℝ} (hc : Tendsto (fun i => energy (v i)) atTop (𝓝 (c^2))) :
    Tendsto (fun i => proj (v i)) atTop (𝓝 (gauss c)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [char_proj,char_gauss]
  have ht := hd.mul_const |t|
  rw [zero_mul] at ht
  have hb := (ht.pow 2).mul (hc.mul_const (t^2))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hb
  apply Complex.continuous_ofReal.continuousAt.tendsto.comp
  refine ((Real.continuous_exp.tendsto _).comp ((hc.mul_const (t^2)).neg.div_const 6)).congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hb
  filter_upwards [hv,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  rw [dist_comm,Real.dist_eq]
  exact char_error _ _ _ hi hi'.le

end Diagonal.Transition.Crossing
