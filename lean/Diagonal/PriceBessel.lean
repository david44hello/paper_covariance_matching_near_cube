-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceOrthogonal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs
variable {n : ℕ} {f : Density n}

def entry (f : Density n) (u : V n) (i j : Fin n) :=
  ∫ x, slope u x i * weight x j ∂omittedLaw f

theorem weighted_slope (hf : IsLaw f) (u a : V n) (j : Fin n) :
    (∫ x, combination u a x * weight x j ∂omittedLaw f) = ∑ i, a i * entry f u i j := by
  have hi (i) : Integrable (fun x => a i * (slope u x i * weight x j)) (omittedLaw f) :=
    (omitted_test hf (g := fun x => slope u x i * weight x j)
      ((slope_cont _ _).mul (weight_cont _))).const_mul (a i)
  simp only [combination,Finset.sum_mul,mul_assoc,integral_finsetSum _ (fun i _ => hi i),
    integral_const_mul,entry]

theorem omitted_slope (hf : IsLaw f) (ht : 0 < tv f (cube n)) (u a : V n) :
    tv f (cube n) * (∫ x, combination u a x ^ 2 ∂omittedLaw f) ≤ ∑ i, a i ^ 2 := by
  have hc := comb_cont u a
  have hi := cube_test_int (h := fun x => combination u a x ^ 2) (hc.pow 2)
  have he (x : V n) : tv f (cube n) * (combination u a x ^ 2 * omitted f x) ≤
      combination u a x ^ 2 * cube n x := by
    rw [mul_left_comm,omitted,mul_div_cancel₀ _ ht.ne']
    exact mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (hf.nonneg x)) ((cube_isLaw n).nonneg x)) (sq_nonneg _)
  rw [omitted_integral hf,← integral_const_mul]
  have hj : Integrable (fun x => tv f (cube n) * (combination u a x ^ 2 * omitted f x)) :=
    hi.mono' ((aestronglyMeasurable_const.mul
      ((hc.pow 2).aestronglyMeasurable.mul (omitted_int hf).aestronglyMeasurable))) (by
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg ht.le (mul_nonneg (sq_nonneg _) (omitted_nonneg f x)))]
        exact he x)
  exact (integral_mono hj hi he).trans (combination_sq u a)

/-- At fixed j, multiplication by w_j is a contraction. Orthogonality
of the coordinate slopes gives a bound uniform in j. -/
theorem bessel (hf : IsLaw f) (ht : 0 < tv f (cube n)) (u : V n) (j : Fin n) :
    tv f (cube n) * (∑ i, (entry f u i j)^2) ≤ 1 := by
  let := omitted_prob hf ht
  let a := fun i => entry f u i j
  let e := tv f (cube n)
  have hc := comb_cont u a
  have hi := omitted_test hf (g := fun x => combination u a x * weight x j)
    (hc.mul (weight_cont _))
  have hj := omitted_test hf (g := fun x => combination u a x ^ 2) (hc.pow 2)
  have h := integral_mono_ae (hi.const_mul (2*e)) ((hj.const_mul (e^2)).add (integrable_const (1:ℝ)))
    (by
      filter_upwards [support_omitted hf] with x hx
      have hw := (weights_bound hx u j).1
      have hw' : (weight x j)^2 ≤ 1 := by nlinarith [sq_abs (weight x j),abs_nonneg (weight x j)]
      simp only [Pi.add_apply]
      linarith only [hw',sq_nonneg (e*combination u a x - weight x j)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,weighted_slope hf,integral_add (hj.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  have he := mul_le_mul_of_nonneg_left (omitted_slope hf ht u a) ht.le
  have ha : (∑ i, a i * entry f u i j) = ∑ i, a i ^ 2 := by simp [a,sq]
  rw [ha] at h
  unfold e at h
  change tv f (cube n) * (∑ i, a i ^ 2) ≤ 1
  linarith only [he,h]

theorem bessel_sum (hf : IsLaw f) (ht : 0 < tv f (cube n)) (u : V n) :
    (∑ i, ∑ j, tv f (cube n) * (entry f u i j - entry f u j i)^2) ≤ 4 * n := by
  let e := tv f (cube n)
  have h : (∑ i, ∑ j, e * (entry f u i j)^2) ≤ n := by
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => bessel hf ht u j)
  have ht' : (∑ i, ∑ j, e * (entry f u j i)^2) ≤ n := by rw [Finset.sum_comm]; exact h
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => show e * (entry f u i j - entry f u j i)^2 ≤
      2 * (e * (entry f u i j)^2) + 2 * (e * (entry f u j i)^2) from
      by linarith only [mul_nonneg (show 0 ≤ e from ht.le) (sq_nonneg (entry f u i j + entry f u j i))]))) ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h ht' ⊢
  linarith only [h,ht']

end Diagonal.Transition.Pairs
