-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ScalarTilt
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

/-! Equal-mean exponential comparison on [-1,1]. The fourth derivative
of a hyperbolic expression gives the uniform constant κ = 1. -/

open Real

abbrev I : Set ℝ := Icc (-1) 1

def M (t : ℝ) := ∫ x in I, exp (t*x)
def L (t : ℝ) := ∫ x in I, x * exp (t*x)
def R (t : ℝ) := ∫ x in I, x^2 * exp (t*x)

lemma int_exp (t : ℝ) : IntegrableOn (fun x => exp (t*x)) I :=
  (show Continuous (fun x => exp (t*x)) by fun_prop).integrableOn_Icc
lemma int_first (t : ℝ) : IntegrableOn (fun x => x * exp (t*x)) I :=
  (show Continuous (fun x => x * exp (t*x)) by fun_prop).integrableOn_Icc
lemma int_second (t : ℝ) : IntegrableOn (fun x => x^2 * exp (t*x)) I :=
  (show Continuous (fun x => x^2 * exp (t*x)) by fun_prop).integrableOn_Icc

lemma ftc {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x) (hc : Continuous f) :
    (∫ x in I, f x) = F 1 - F (-1) := by
  rw [I, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)

lemma endpoint (t : ℝ) : t * M t = 2 * sinh t ∧ t * L t + M t = 2 * cosh t ∧
    t * (M t - R t) = 2 * L t := by
  have hd (x : ℝ) : HasDerivAt (fun y => exp (t*y)) (t * exp (t*x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul t).exp
  have h₁ (x : ℝ) : HasDerivAt (fun y => y * exp (t*y))
      (t * (x * exp (t*x)) + exp (t*x)) x := by
    convert (hasDerivAt_id' x).mul (hd x) using 1
    ring
  have h₂ (x : ℝ) : HasDerivAt (fun y => (1-y^2) * exp (t*y))
      (t * (exp (t*x) - x^2 * exp (t*x)) - 2 * (x * exp (t*x))) x := by
    convert (((hasDerivAt_id' x).pow 2).const_sub 1).mul (hd x) using 1
    simp only [Pi.pow_apply]
    ring
  have h := ftc hd (by fun_prop)
  have g := ftc h₁ (by fun_prop)
  have k := ftc h₂ (by fun_prop)
  rw [integral_const_mul] at h
  rw [integral_add ((int_first t).const_mul t) (int_exp t), integral_const_mul] at g
  rw [integral_sub (((int_exp t).sub' (int_second t)).const_mul t) ((int_first t).const_mul 2),
    integral_const_mul, integral_const_mul, integral_sub (int_exp t) (int_second t)] at k
  simp only [mul_one, mul_neg, one_mul, neg_mul, neg_sq, one_pow, sub_self, zero_mul] at h g k
  unfold M L R
  rw [sinh_eq, cosh_eq]
  exact ⟨by linarith only [h], by linarith only [g], by linarith only [k]⟩


lemma derivative_nn {g f : ℝ → ℝ} (h : ∀ x, HasDerivAt g (f x) x)
    (hf : Continuous f) (h0 : g 0 = 0) (hn : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∀ x, 0 ≤ x → 0 ≤ g x := by
  intro x hx
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => h y) (hf.intervalIntegrable 0 x)
  rw [h0, sub_zero] at he
  rw [← he]
  exact intervalIntegral.integral_nonneg hx (fun y hy => hn y hy.1)

lemma hyper_pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^2 + x * sinh x - 4 * cosh x + 4 := by
  apply derivative_nn (f := fun x => 2*x + x*cosh x - 3*sinh x) _ (by fun_prop) (by simp)
  · apply derivative_nn (f := fun x => 2 - 2*cosh x + x*sinh x) _ (by fun_prop) (by norm_num)
    · apply derivative_nn (f := fun x => x*cosh x - sinh x) _ (by fun_prop) (by simp)
      · apply derivative_nn (f := fun x => x*sinh x) _ (by fun_prop) (by simp)
        · exact fun x hx => mul_nonneg hx (sinh_nonneg_iff.mpr hx)
        intro x
        convert ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
        ring
      intro x
      convert (((hasDerivAt_cosh x).const_mul 2).const_sub 2).add
        ((hasDerivAt_id' x).mul (hasDerivAt_sinh x)) using 1
      ring
    intro x
    convert (((hasDerivAt_id' x).const_mul 2).add ((hasDerivAt_id' x).mul
      (hasDerivAt_cosh x))).sub ((hasDerivAt_sinh x).const_mul 3) using 1
    ring
  intro x
  convert ((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).mul
    (hasDerivAt_sinh x))).sub ((hasDerivAt_cosh x).const_mul 4)).add_const 4 using 1
  ring


lemma M_pos (t : ℝ) : 0 < M t := by
  rw [M, I, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun _ _ => exp_nonneg _)
    ⟨0, by norm_num, exp_pos _⟩

lemma continuous_mom {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x in I, f t x) := by
  simp_rw [I, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const

lemma match_mean (a : ℝ) (ha : |a| < 1) : ∃ t, L t = a * M t := by
  let T := 1 / (1 - |a|)
  have ht : 0 < T := one_div_pos.mpr (sub_pos.mpr ha)
  have hc : Continuous (fun t => L t - a * M t) := by
    have hM : Continuous M := continuous_mom (f := fun t x => exp (t*x)) (by unfold Function.uncurry; fun_prop)
    have hL : Continuous L := continuous_mom (f := fun t x => x * exp (t*x)) (by unfold Function.uncurry; fun_prop)
    exact hL.sub (continuous_const.mul hM)
  have he : T * (1 - |a|) = 1 := one_div_mul_cancel (sub_pos.mpr ha).ne'
  have hb (t : ℝ) (h : |t| = T) : |a| * M t ≤ t * L t / T := by
    rw [le_div_iff₀ ht]
    obtain ⟨h₁,h₂,_⟩ := endpoint t
    have hs : T * M t ≤ 2 * cosh t := by
      rw [← h, ← abs_of_pos (M_pos t), ← abs_mul, h₁, abs_le, sinh_eq, cosh_eq]
      constructor <;> linarith [exp_pos t, exp_pos (-t)]
    linarith only [h₂, hs, congrArg (fun y => y * M t) he]
  have hl : L (-T) - a * M (-T) ≤ 0 := by
    have h := hb (-T) (by simp [abs_of_pos ht])
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ ht.ne'] at h
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs a) (M_pos (-T)).le]
  have hr : 0 ≤ L T - a * M T := by
    have h := hb T (abs_of_pos ht)
    rw [mul_div_cancel_left₀ _ ht.ne'] at h
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (M_pos T).le]
  obtain ⟨t,_,h⟩ := intermediate_value_Icc (show -T ≤ T by linarith) hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hl,hr⟩)
  exact ⟨t, sub_eq_zero.mp h⟩


lemma hyper (t : ℝ) : 0 ≤ t^2 + t * sinh t * cosh t - 2 * sinh t ^ 2 := by
  have h : 0 ≤ (2*t)^2 + (2*t)*sinh (2*t) - 4*cosh (2*t) + 4 := by
    rcases le_total 0 (2*t) with hp | hp
    · exact hyper_pos _ hp
    simpa only [neg_sq, sinh_neg, neg_mul_neg, cosh_neg] using hyper_pos _ (neg_nonneg.mpr hp)
  rw [sinh_two_mul, cosh_two_mul] at h
  linarith only [h, cosh_sq_sub_sinh_sq t]

lemma raw_variance (t : ℝ) : 3 * R t * M t ≤ M t ^ 2 + 2 * L t ^ 2 := by
  by_cases ht : t = 0
  · subst t
    unfold M L R I
    simp only [zero_mul, exp_zero, mul_one, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    rw [integral_id, integral_pow]
    norm_num
  obtain ⟨h₁,h₂,h₃⟩ := endpoint t
  have he : t^2 * (M t ^ 2 + 2 * L t ^ 2 - 3 * R t * M t) =
      8 + 4 * cosh t * M t - 4 * M t ^ 2 := by
    calc
      _ = 2 * ((t * L t + M t)^2 + (t * L t + M t)*M t - 2*M t^2 - (t*M t)^2) := by
        linear_combination 3*t*M t*h₃
      _ = _ := by
        rw [h₁,h₂]
        linear_combination 8 * cosh_sq_sub_sinh_sq t
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero ht)
  rw [he]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero ht)
  have key : t^2 * (8 + 4 * cosh t * M t - 4 * M t ^ 2) =
      8*t^2 + 4 * cosh t * t * (t * M t) - 4 * (t * M t)^2 := by ring
  rw [key,h₁]
  linarith only [hyper t]

def tilt (t : ℝ) := I.indicator (fun x => exp (t*x) / M t)

lemma tilt_on {x : ℝ} (t : ℝ) (hx : x ∈ I) :
    tilt t x = exp (t*x) / M t := indicator_of_mem hx _

lemma tilt_off {x : ℝ} (t : ℝ) (hx : x ∉ I) :
    tilt t x = 0 := indicator_of_notMem hx _

lemma tilt_int (t : ℝ) : Integrable (tilt t) :=
  IntegrableOn.integrable_indicator ((int_exp t).div_const (M t)) measurableSet_Icc

lemma tilt_mass (t : ℝ) : (∫ x, tilt t x) = 1 := by
  rw [tilt, integral_indicator measurableSet_Icc, integral_div, ← M, div_self (M_pos t).ne']

lemma times_tilt (t : ℝ) (φ : ℝ → ℝ) :
    (fun x => φ x * tilt t x) = I.indicator (fun x => φ x * exp (t*x) / M t) := by
  funext x
  by_cases hx : x ∈ I
  · rw [tilt_on t hx, indicator_of_mem hx, mul_div_assoc]
  rw [tilt_off t hx, indicator_of_notMem hx, mul_zero]

lemma tilt_second_int (t : ℝ) : Integrable (fun x => x^2 * tilt t x) := by
  rw [times_tilt t (fun x => x^2)]
  exact IntegrableOn.integrable_indicator ((int_second t).div_const (M t)) measurableSet_Icc

lemma tilt_mean (t : ℝ) : (∫ x, x * tilt t x) = L t / M t := by
  rw [times_tilt t (fun x => x), integral_indicator measurableSet_Icc, integral_div]
  rfl

lemma tilt_second (t : ℝ) : (∫ x, x^2 * tilt t x) = R t / M t := by
  rw [times_tilt t (fun x => x^2), integral_indicator measurableSet_Icc, integral_div]
  rfl

lemma tilt_variance (t : ℝ) :
    3 * (∫ x, x^2 * tilt t x) ≤ 1 + 2 * (∫ x, x * tilt t x)^2 := by
  rw [tilt_mean, tilt_second]
  have hp := M_pos t
  field_simp
  linarith only [raw_variance t]

end Diagonal.OneDim
