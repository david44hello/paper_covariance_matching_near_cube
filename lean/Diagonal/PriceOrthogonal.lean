-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Price
public import Diagonal.PriceResidual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs
open Diagonal.Transition.Tilt
variable {n : ℕ}

theorem cube_pair (i j : Fin n) (hij : i ≠ j) (g h : ℝ → ℝ) :
    (∫ x : V n, g (x i) * h (x j) * cube n x) = avg g * avg h := by
  let a := fun (k : Fin n) (t : ℝ) => if k = i then g t else 1
  let b := fun (k : Fin n) (t : ℝ) => if k = j then h t else 1
  have he (k : Fin n) : (∫ t, a k t * b k t * Linear.box t) =
      (if k = i then avg g else 1) * (if k = j then avg h else 1) := by
    by_cases hk : k = i
    · subst k
      simp [a,b,hij,avg]
    by_cases hk' : k = j
    · subst k
      simp [a,b,hk,avg]
    simpa [a,b,hk,hk'] using Linear.box_one
  have hprod := Linear.box_eq (fun k t => a k t * b k t)
  simp only [he,Finset.prod_mul_distrib,Fintype.prod_ite_eq'] at hprod
  simpa only [a,b,Fintype.prod_ite_eq'] using hprod

theorem slope_avg (a : ℝ) : avg (fun t => (if 0 ≤ a then (1:ℝ) else -1) * endpointSlope t) = 0 := by
  rw [avg_mul,avg_odd (g := endpointSlope) (by intro t; simp [endpointSlope]),mul_zero]

theorem slope_cont (u : V n) (i : Fin n) : Continuous (fun x : V n => slope u x i) := by
  unfold slope endpointSlope
  fun_prop

theorem weight_cont (i : Fin n) : Continuous (fun x : V n => weight x i) := by
  unfold weight endpointWeight
  fun_prop

theorem cube_test_int {h : V n → ℝ} (hc : Continuous h) :
    Integrable (fun x => h x * cube n x) :=
  Linear.continuous_int hc (cube_isLaw n).integrable cube_off_Q

theorem slope_orthogonal (u : V n) (i j : Fin n) (hij : i ≠ j) :
    (∫ x, slope u x i * slope u x j * cube n x) = 0 := by
  unfold slope
  rw [cube_pair i j hij (fun t => (if 0 ≤ u i then (1:ℝ) else -1) * endpointSlope t)
    (fun t => (if 0 ≤ u j then (1:ℝ) else -1) * endpointSlope t),slope_avg,zero_mul]

theorem slope_diag (u : V n) (i : Fin n) :
    (∫ x, slope u x i * slope u x i * cube n x) ≤ 1 := by
  have hc := slope_cont u i
  have h := cube_isLaw n
  refine (integral_mono (cube_test_int (h := fun x => slope u x i * slope u x i) (hc.mul hc))
    h.integrable ?_).trans_eq h.mass
  intro x
  by_cases hx : x ∈ Q n
  · apply mul_le_of_le_one_left (h.nonneg x)
    have he := (weights_bound hx u i).2.1
    nlinarith [abs_nonneg (slope u x i),sq_abs (slope u x i)]
  simp [cube_off_Q x hx]

def combination (u a : V n) (x : V n) := ∑ i, a i * slope u x i

theorem comb_cont (u a : V n) : Continuous (combination u a) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (slope_cont u i))

theorem combination_sq (u a : V n) :
    (∫ x, combination u a x ^ 2 * cube n x) ≤ ∑ i, a i ^ 2 := by
  let F := fun (i j : Fin n) (x : V n) => a i * a j * (slope u x i * slope u x j * cube n x)
  have hi (i j) : Integrable (F i j) :=
    (cube_test_int (h := fun x => slope u x i * slope u x j)
      ((slope_cont _ _).mul (slope_cont _ _))).const_mul _
  have he (x) : combination u a x ^ 2 * cube n x = ∑ i, ∑ j, F i j x := by
    simp only [combination,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold F; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_eq_single i]
  · unfold F
    rw [integral_const_mul,← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (slope_diag _ _)
  · intro j _ hj
    unfold F
    rw [integral_const_mul,slope_orthogonal u i j (Ne.symm hj),mul_zero]
  · simp

end Diagonal.Transition.Pairs
