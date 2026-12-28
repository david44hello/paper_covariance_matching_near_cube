-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceIdentities

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs
open PriceSums
variable {n : ℕ} {f : Density n} {i j : Fin n}

theorem pair_bound (hf : IsLaw f) (ht : 0 < tv f (cube n))
    (hs : tv f (cube n) < 1/200) (hij : i ≠ j) (u : V n) :
    -(∫ x, secondTerm u x i j ∂omittedLaw f) ≤
      100 * (tv f (cube n) * (entry f u i j - entry f u j i)^2) := by
  let e := tv f (cube n)
  let p := occupancy f i j (signAt u i) (-signAt u j) 0
  let R := -(∫ x, secondTerm u x i j ∂omittedLaw f)
  let D := entry f u i j - entry f u j i
  have hlow : 1/100 ≤ p := occupancy_lower hf ht hs hij u
  have hh := log_second (occupancy_log hf i j (signAt u i) (-signAt u j))
    (lt_of_lt_of_le (by norm_num) hlow)
    (occupancy_deriv hf i j (sign_abs _ _) (by rw [abs_neg,sign_abs])) (occupancy_second hf i j u)
  rw [first_eq hf ht hij,retained_integral hf ht (second_cont i j u),second_cube hij] at hh
  change (0 - e * _) * p ≤ (-e * D)^2 at hh
  have he : 0 < e := ht
  have hd : 0 ≤ e*D^2 := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos he (lt_of_lt_of_le (by norm_num) hlow))
  change e*p*R ≤ e*p*(100*(e*D^2))
  unfold R
  linarith only [hh,mul_le_mul_of_nonneg_right hlow (show 0 ≤ e^2*D^2 by positivity)]

theorem all_pairs (hf : IsLaw f) (ht : 0 < tv f (cube n)) (hs : tv f (cube n) < 1/200) (u : V n) :
    -(400*n) ≤ pairScore f u := by
  let J := fun i => Finset.univ.filter (fun j : Fin n => i < j)
  let R := fun i j x => secondTerm u x i j
  let W := fun i j => tv f (cube n) * (entry f u i j - entry f u j i)^2
  have hi (i j) : Integrable (R i j) (omittedLaw f) := omitted_test hf (second_cont _ _ _)
  have hrow (i) : Integrable (fun x => ∑ j ∈ J i, R i j x) (omittedLaw f) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have h (i) : -(∫ x, ∑ j ∈ J i, R i j x ∂omittedLaw f) ≤ 100 * (∑ j, W i j) := by
    rw [integral_finsetSum _ (fun j _ => hi i j),← Finset.sum_neg_distrib,Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (J i))
      (f := fun j => 100 * W i j) (by intro j _ _; unfold W; positivity))
    refine Finset.sum_le_sum fun j hj => pair_bound hf ht hs (ne_of_lt (Finset.mem_filter.mp hj).2) u
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_neg_distrib,← Finset.mul_sum] at h2
  have hb : ∑ i, ∑ j, W i j ≤ 4*n := bessel_sum hf ht u
  simp only [pairScore,pairSum_eq_sum_lt]
  change -(400*(n:ℝ)) ≤ ∫ x, ∑ i, ∑ j ∈ J i, R i j x ∂omittedLaw f
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  linarith only [h2,hb]

end Diagonal.Transition.Pairs
