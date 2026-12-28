-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderMGF
public import Diagonal.CapOrderSelect

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Crossing (avg good_cont avg_mono avg_add avg_mul avg_const)
open Linear (box)

theorem lap_mono {x y : ℝ} (h : |x| ≤ |y|) : lap x ≤ lap y := by
  have he (x) : lap x = ∫ t, Real.cosh (x*t)*box t := by
    simpa only [lap,one_mul] using Linear.box_symm x (g:=fun _ => 1) continuous_const (fun _ => rfl)
  rw [he,he]
  have hi (z : ℝ) : Integrable (fun t => Real.cosh (z*t)*box t) := by
    have ht : (fun t => Real.cosh (z*t)*box t) = I.indicator (fun t => Real.cosh (z*t)*(1/2)) := by
      ext t; simp [I,box,indicator,mul_ite]
    rw [ht]
    exact ((by fun_prop : Continuous (fun t => Real.cosh (z*t)*(1/2))).integrableOn_Icc).integrable_indicator measurableSet_Icc
  apply integral_mono (hi x) (hi y)
  intro t
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ box t from indicator_nonneg (fun _ _ => by norm_num) _)
  rw [Real.cosh_le_cosh, abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem lap_edge {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (x : ℝ) :
    Real.log (δ/2) + |x| *(1-δ) ≤ Real.log (lap x) := by
  have he : δ/2 * Real.exp (|x| *(1-δ)) ≤ lap |x| := by
    rw [lap,Linear.box_mul (fun y => Real.exp (|x| *y)),
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have hi : Continuous (fun y => Real.exp (|x| *y)) := by fun_prop
    have h1 : (∫ _y in Ioc (1-δ) 1, Real.exp (|x| *(1-δ))) ≤
        ∫ y in Ioc (1-δ) 1, Real.exp (|x| *y) :=
      setIntegral_mono_on continuous_const.integrableOn_Ioc hi.integrableOn_Ioc measurableSet_Ioc
        (fun y hy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.1.le (abs_nonneg _)))
    have h2 := setIntegral_mono_set (μ:=volume) (hi.integrableOn_Ioc (a:= -1) (b:=1))
      (Eventually.of_forall (fun y => (Real.exp_pos _).le))
      (Eventually.of_forall (show Ioc (1-δ) 1 ⊆ Ioc (-1:ℝ) 1 from
        Ioc_subset_Ioc_left (by linarith)))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc, max_eq_left (by linarith)] at h1
    linarith
  have hh := Real.log_le_log (by positivity) (he.trans (lap_mono (x:=|x|) (y:=x) (abs_abs _).le))
  rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at hh

theorem lap_far {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/8) :
    ∃ s : ℝ, 1 ≤ s ∧ 4 ≤ δ*s ∧ ∀ x : ℝ, |x| ≤ 1-4*δ →
      (1+δ)*s*x^2 ≤ Real.log (lap (s*x)) := by
  let Z := 1 + |Real.log (δ/2)| / δ
  have hZ : 0 < Z := by unfold Z; positivity
  let s := 4/δ + 10^7*Z^2 + 100
  have hS : 100 ≤ s := by unfold s; linarith [show (0:ℝ) < 4/δ by positivity,sq_nonneg Z]
  have hs : 0 < s := by linarith
  refine ⟨s,by linarith,?_,?_⟩
  · unfold s; rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    linarith [mul_nonneg hd.le (sq_nonneg Z)]
  intro x hx
  rcases le_total Z |s*x| with h|h
  · have h1 := mul_le_mul_of_nonneg_left h hd.le
    unfold Z at h1
    rw [mul_add,mul_div_cancel₀ _ hd.ne'] at h1
    apply le_trans _ (lap_edge hd (by linarith) (s*x))
    have h2 : (1+δ)*|x| ≤ 1-2*δ := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (s*x))
    rw [abs_mul,abs_of_pos hs] at *
    have h4 : (1+δ)*|x| *(s*|x|) = (1+δ)*s*x^2 := by
      rw [show (1+δ)*|x| *(s*|x|) = (1+δ)*s*|x|^2 by ring,sq_abs]
    linarith only [h1,hd,h3,h4,neg_le_abs (Real.log (δ/2))]
  have hq : (1+δ)*s*x^2 ≤ |s*x|^2/100 := by
    rw [sq_abs,mul_pow]
    have h1 : 1+δ ≤ s/100 := by
      have hz : 1 ≤ Z := le_add_of_nonneg_right (by positivity)
      unfold s
      nlinarith [show 0 < 4/δ by positivity]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hs.le (sq_nonneg x))]
  rcases le_total |s*x| (1/100) with hh|hh
  · have hl := (lap_bounds (abs_nonneg (s*x)) (by linarith)).1
    have hm := Real.log_le_log (zero_lt_one.trans_le (Linear.box_exp _).1)
      (lap_mono (x:=|s*x|) (y:=s*x) (abs_abs _).le)
    exact hq.trans (le_trans (by nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg |s*x|)])
      (hl.trans hm))
  have hl := (lap_bounds (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)).1
  have hm := Real.log_le_log (zero_lt_one.trans_le (Linear.box_exp _).1)
    (lap_mono (x:=1/100) (y:=s*x) (by rwa [abs_of_pos (by norm_num : (0:ℝ)<1/100)]))
  have hh' : (1+δ)*s*x^2 ≤ 1/1000000 := by
    have h1 : 10^7*Z^2 ≤ s := by unfold s; linarith [show 0 < 4/δ by positivity]
    have h2 := pow_le_pow_left₀ (abs_nonneg (s*x)) h 2
    rw [sq_abs,mul_pow] at h2
    apply le_of_mul_le_mul_left _ hs
    linarith only [h1,h2, mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg s) (sq_nonneg x)),
      sq_nonneg Z]
  exact hh'.trans (le_trans (by norm_num) (hl.trans hm))

def excess (v : V n) (x : V n) := max 0 (|v ⬝ᵥ x| - 1)
@[fun_prop] theorem excess_cont (v : V n) : Continuous (excess v) := by
  unfold excess dotProduct; fun_prop


theorem excess_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/8) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (v : V n), |v ⬝ᵥ v - 1| ≤ δ/4 →
      (∀ i, |v i| ≤ 1-4*δ) → c ≤ avg (excess v) := by
  obtain ⟨s,hs,hδ,h⟩ := lap_far hd hu
  let z := 4*s^2
  have hs' : 0 < s := by linarith
  refine ⟨1/(s*Real.exp z),by positivity,?_⟩
  intro n v hv he
  let E (t : ℝ) (x : V n) := Real.exp (t*(v ⬝ᵥ x))
  have hc (t) : Continuous (E t) := by unfold E dotProduct; fun_prop
  have hlow : Real.exp (s+2) ≤ avg (E s) := by
    have hm : avg (E s) = ∏ i, lap (s*v i) := by
      have hi := Linear.box_eq (fun i y => Real.exp (s*v i*y))
      simpa only [avg,E,dotProduct,Finset.mul_sum,Real.exp_sum,lap,mul_assoc] using hi
    have hp (i) : 0 < lap (s*v i) := zero_lt_one.trans_le (Linear.box_exp _).1
    rw [hm, ← Real.log_le_log_iff (Real.exp_pos _) (Finset.prod_pos fun i _ => hp i),
      Real.log_exp,Real.log_prod (fun i _ => (hp i).ne')]
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h (v i) (he i)
    rw [← Finset.mul_sum] at hh
    apply le_trans _ hh
    have hy : 1+δ/2 ≤ (1+δ)*(∑ i, v i^2) := by
      simp only [sq]
      rw [abs_le] at hv
      change _ ≤ (1+δ)*(v ⬝ᵥ v)
      nlinarith
    linarith only [hδ,mul_le_mul_of_nonneg_left hy hs'.le]
  have hhigh : avg (E (2*s)) ≤ Real.exp z := by
    have h1 := (Linear.mgf_bounds ((2*s) • v)).2
    have hh (x) : Linear.dot ((2*s) • v) x = 2*s*(v ⬝ᵥ x) := by
      rw [Linear.dot_comm,Linear.dot_smul,Linear.dot_comm];rfl
    simp_rw [hh] at h1
    apply h1.trans
    rw [dotProduct_smul,smul_eq_mul,Real.exp_le_exp]
    unfold z
    have hv' : v ⬝ᵥ v ≤ 2 := by
      linarith [(abs_le.mp hv).2]
    linarith only [mul_le_mul_of_nonneg_left hv' (sq_nonneg s)]
  have ht : avg (E s) ≤ avg (fun x => Real.exp (s+1) +
      Real.exp (-z)*E (2*s) x + (s*Real.exp z)*excess v x) := by
    apply avg_mono (good_cont (hc _)) (good_cont (by fun_prop))
    intro x _
    have h0 : 0 ≤ excess v x := le_max_left _ _
    have h1 : |v ⬝ᵥ x| - 1 ≤ excess v x := le_max_right _ _
    unfold E
    rcases le_total (s*(v ⬝ᵥ x)) (s+1) with hl|hl
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (Real.exp_le_exp.mpr hl)
        (by positivity)) (by positivity)
    rcases le_total z (s*(v ⬝ᵥ x)) with hx|hx
    · rw [← Real.exp_add]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (Real.exp_le_exp.mpr (by linarith))) (by positivity)
    have hy : 1 ≤ s * excess v x := by nlinarith [le_abs_self (v ⬝ᵥ x)]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (Real.exp_le_exp.mpr hx).trans (by
      linarith only [mul_le_mul_of_nonneg_left hy (Real.exp_pos z).le])
  rw [avg_add (good_cont (by fun_prop)) (good_cont (by fun_prop)),
    avg_add (good_cont continuous_const) (good_cont (by fun_prop)),
    avg_const,avg_mul,avg_mul] at ht
  have h2 := mul_le_mul_of_nonneg_left hhigh (Real.exp_pos (-z)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h2
  have h3 : 2 * Real.exp (s+1) ≤ Real.exp (s+2) := by
    rw [show s+2 = 1+(s+1) by ring, Real.exp_add 1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [div_le_iff₀ (by positivity : 0 < s*Real.exp z)]
  linarith only [ht,h2,h3,hlow,hs,Real.add_one_le_exp (s+1)]

end Diagonal.Transition.CapOrder
