-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingMoment

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

def coeff (k : ℕ) : ℝ := (-1:ℝ)^k / k.factorial
def partialSum (k : ℕ) (m : ℕ → ℝ) := ∑ j ∈ Finset.range k, coeff j * m j
def factorials (m j : ℕ) : ℝ := m.descFactorial j

theorem term_choose (m j : ℕ) :
    coeff j * factorials m j = (-1 : ℝ)^j * m.choose j := by
  rw [coeff,factorials,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem alternating (m k : ℕ) :
    partialSum (k+1) (factorials (m+1)) = (-1 : ℝ)^k * m.choose k := by
  unfold partialSum
  induction k with
  | zero => simp [term_choose]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,term_choose,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

theorem binomial_error (m k : ℕ) :
    |flag (m = 0) - partialSum (k+1) (factorials m)| ≤
      (1 / ((k+1).factorial : ℝ)) * factorials m (k+1) := by
  rw [show factorials m (k+1) = ((m.descFactorial (k+1)):ℝ) by rfl,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity),one_mul]
  cases m with
  | zero =>
    have hh : partialSum (k+1) (factorials 0) = 1 := by
      simp only [partialSum,term_choose]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
        simp
      · simp
    simp [hh,flag]
  | succ m =>
    simp only [flag,Nat.succ_ne_zero,↓reduceIte,zero_sub,abs_neg,alternating,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,Nat.choose_succ_succ,Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem taylor_error (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - partialSum k (fun j => x^j)| ≤ (1/2:ℝ)^k * Real.exp (2*x) := by
  have h : Tendsto (fun n => ∑ j ∈ Finset.range n, (-x)^j / (j.factorial:ℝ))
      atTop (𝓝 (Real.exp (-x))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-x)).tendsto_sum_nat
  have he : partialSum k (fun j => x^j) = ∑ j ∈ Finset.range k, (-x)^j / (j.factorial:ℝ) := by
    unfold partialSum coeff
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow]
    ring
  refine le_of_tendsto ((h.sub_const _).abs) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [he,← Finset.sum_Ico_eq_sub _ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.Ico k n, (1/2:ℝ)^k * ((2*x)^i / (i.factorial:ℝ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_div,abs_pow,abs_neg,abs_of_nonneg hx,Nat.abs_cast]
      have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        (Finset.mem_Ico.mp hi).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hp
        (show 0 ≤ (2*x)^i / (i.factorial:ℝ) by positivity))
      rw [mul_pow,mul_div_assoc',← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num),one_pow,one_mul]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
        (Real.sum_le_exp_of_nonneg (show 0 ≤ 2*x by positivity) n)) (by positivity)
      · exact fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intros; positivity

theorem pow_tail (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1/(k.factorial : ℝ)) * x^k ≤ (1/2:ℝ)^k * Real.exp (2*x) := by
  have hp := Real.pow_div_factorial_le_exp (2*x) (by positivity) k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1/2:ℝ)^k))
  rw [mul_pow, one_div (2:ℝ), inv_pow]
  field_simp
  exact le_rfl

variable (P : Sq n) (I : Finset (Fin n))

def zero (x : V n) := flag (count P I x = 0)

theorem no_cross (x : V n) :
    count P I x = 0 ↔ ∀ i ∈ I, |x i + P i ⬝ᵥ x| ≤ 1 := by
  simp [count,viol,Finset.filter_eq_empty_iff,Subtype.forall]

theorem zero_good : Good (zero P I) := by
  apply good_bdd (K := 1)
  · unfold zero flag
    simp_rw [no_cross]
    apply Measurable.ite _ measurable_const measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (by unfold dotProduct; fun_prop) measurable_const
  · intro x
    rw [zero,abs_of_nonneg (flag_mem _).1]
    exact (flag_mem _).2

def fac (k : ℕ) := avg (fun x => factorials (count P I x) k)
def mom (k : ℕ) := avg (fun x => intensity P I x ^ k)

theorem avg_partial (k : ℕ) (m : V n → ℕ → ℝ) (h : ∀ i, Good (fun x => m x i)) :
    Good (fun x => partialSum k (m x)) ∧
    avg (fun x => partialSum k (m x)) = partialSum k (fun i => avg (fun x => m x i)) := by
  have hi (i) : Good (fun x => coeff i * m x i) := by
    simp only [Good,mul_assoc]; exact Integrable.const_mul (h i) _
  constructor
  · simp only [partialSum,Good,Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hi i
  · unfold partialSum
    rw [avg_sum _ (fun i x => coeff i * m x i) (fun i _ => hi i)]
    simp only [avg_mul]

theorem bonferroni (k : ℕ) :
    |avg (zero P I) - partialSum (k+1) (fac P I)| ≤
      (1 / ((k+1).factorial : ℝ)) * fac P I (k+1) := by
  obtain ⟨hi,he⟩ := avg_partial (k+1) (fun x => factorials (count P I x)) (falling_good P I)
  unfold fac
  rw [← he,← avg_mul]
  refine avg_err (zero_good _ _) hi ?_ (fun x _ => binomial_error _ _)
  simp only [Good,mul_assoc]
  exact Integrable.const_mul (falling_good P I (k+1)) _

theorem shift_eq :
    shiftMean (Envelope.erase P I) = avg (fun x => Real.exp (-intensity P I x)) := by
  simp only [shiftMean,avg,intensity_eq,neg_div,mul_comm (cube _ _)]

theorem exp_approx (k : ℕ) {K : ℝ} (hK : total P I ≤ K) :
    |shiftMean (Envelope.erase P I) - partialSum k (mom P I)| ≤
      (1/2:ℝ)^k * (2 * Real.exp ((2*K)^2/2)) ∧
    (1/(k.factorial:ℝ)) * mom P I k ≤ (1/2:ℝ)^k * (2 * Real.exp ((2*K)^2/2)) := by
  have h := mul_le_mul_of_nonneg_left (intensity_exp P I hK)
    (show 0 ≤ (1/2:ℝ)^k by positivity)
  rw [← avg_mul] at h
  obtain ⟨hi,he⟩ := avg_partial k (fun x i => intensity P I x ^ i)
    (fun i => good_cont (by fun_prop))
  unfold mom
  rw [shift_eq, ← he,← avg_mul]
  exact ⟨(avg_err (good_cont (by fun_prop)) hi (good_cont (by fun_prop))
      (fun x _ => taylor_error k (intensity_nn P I x))).trans h,
    (avg_mono (good_cont (by fun_prop)) (good_cont (by fun_prop))
      (fun x _ => pow_tail k (intensity_nn P I x))).trans h⟩

section Limit

variable {N : Dims} {R : ∀ i, Sq (N i)} {J : ∀ i, Finset (Fin (N i))}

theorem partial_limit (hr : Regular (N := N) R J) (k : ℕ) :
    Tendsto (fun i => partialSum k (fac (R i) (J i)) - partialSum k (mom (R i) (J i)))
      atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun i =>
      coeff j * (fac (R i) (J i) j - mom (R i) (J i) j)) atTop (𝓝 0) := by
    simpa only [mul_zero,fac,mom,factorials] using (factorial_moments hr j).const_mul (coeff j)
  simpa only [partialSum,← Finset.sum_sub_distrib,mul_sub,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.range k) (fun j _ => h j)

/-- Equation (transitionzero) with partial row sets, also along subsequences. -/
theorem transition_zero (hr : Regular (N := N) R J) :
    Tendsto (fun i => avg (zero (R i) (J i)) - shiftMean (Envelope.erase (R i) (J i)))
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hr.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  let B := 2 * Real.exp ((2*K)^2/2)
  have ht : Tendsto (fun k : ℕ => (1/2:ℝ)^(k+1) * B) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simpa [pow_succ] using (hh.mul_const (1/2:ℝ)).mul_const B
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε')).exists
  have hp := (partial_limit hr (k+1)).abs
  have hf := (factorial_moments hr (k+1)).const_mul (1/((k+1).factorial:ℝ))
  rw [abs_zero] at hp
  rw [mul_zero] at hf
  filter_upwards [hK, hp.eventually (gt_mem_nhds hε'),hf.eventually (gt_mem_nhds hε')]
    with i hi h₁ h₂
  change (1/((k+1).factorial:ℝ)) * (fac (R i) (J i) (k+1) - mom (R i) (J i) (k+1)) < _ at h₂
  rw [mul_sub] at h₂
  have ha := (bonferroni (R i) (J i) k)
  obtain ⟨hb,hc⟩ := exp_approx (R i) (J i) (k+1) hi
  rw [Real.dist_eq,sub_zero]
  unfold B at hk
  refine lt_of_le_of_lt (abs_sub_le _ (partialSum (k+1) (fac (R i) (J i))) _) ?_
  have hh := abs_sub_le (partialSum (k+1) (fac (R i) (J i)))
    (partialSum (k+1) (mom (R i) (J i))) (shiftMean (Envelope.erase (R i) (J i)))
  rw [abs_sub_comm (shiftMean _)] at hb
  linarith only [ha,hb,hc,hk,h₁,h₂,hh]

end Limit

end Diagonal.Transition.Crossing
