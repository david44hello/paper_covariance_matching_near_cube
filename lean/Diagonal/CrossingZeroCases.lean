-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroAxis
public import Diagonal.CrossingZeroBound

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)

/-- Triangle inequality in the form used after counting violations. -/
theorem proj_intensity (P : Sq n) (I : Finset (Fin n)) :
    absoluteProjection (combined P I) / 2 ≤ avg (intensity P I) := by
  have he : absoluteProjection (combined P I) / 2 =
      avg (fun x => |combined P I ⬝ᵥ x| / 2) := by
    simp only [absoluteProjection,avg,div_mul_eq_mul_div,integral_div]
  rw [he]
  refine avg_mono (good_cont (by unfold dotProduct; fun_prop)) (good_cont (intensity_cont _ _))
    fun x _ => ?_
  have hh : intensity P I x = (∑ i ∈ I, |off P i ⬝ᵥ x|) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_attach I (fun i => L P i x)
  rw [combined,sum_dotProduct,hh]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)

/-- With all rows retained, the only cost in the axial projection is the
sum of the removed diagonal coefficients. -/
theorem proj_all (hn : 0 < n) {P : Sq n} {r q : ℝ} (hg : gramForm P r q) :
    Real.sqrt n * (n*q-r) / 2 - diagSum P Finset.univ ≤
      |axis n ⬝ᵥ combined P Finset.univ| := by
  have hn' : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hs : 0 < Real.sqrt n := by positivity
  have he : (∑ j, combined P Finset.univ j) = (∑ i, ∑ j, P i j) - ∑ i, P i i := by
    simp only [combined,Finset.sum_apply,← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := split_diag P i (fun _ => 1)
    simp only [dotProduct,mul_one] at hh
    linarith
  have hd : -(∑ i, P i i) ≤ diagSum P Finset.univ :=
    (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)
  rw [axis_apply,diagProj,he]
  refine le_trans ?_ (neg_le_abs _)
  rw [← neg_div, le_div_iff₀ hs]
  have hh := congrArg (fun x : ℝ => x * (n*q-r)) (Real.sq_sqrt (Nat.cast_nonneg n))
  nlinarith only [hh,sum_projection hg,hd,le_mul_of_one_le_right (diagSum_nn P Finset.univ) hn']

theorem form_intensity {P : Sq n} {u d : ℝ} (h : form P u d) (hn : 0 < n) :
    avg (intensity P Finset.univ) ≤
      Real.sqrt n * |d| * absoluteProjection (axis n) / 2 + |d| := by
  let v := fun _ : Fin n => d
  let g := fun x : V n => (1/2:ℝ) * |v ⬝ᵥ x|
  have hc : Continuous g := by unfold g dotProduct; fun_prop
  have he : avg g = Real.sqrt n * |d| * absoluteProjection (axis n) / 2 := by
    have hh (x : V n) : |v ⬝ᵥ x| = Real.sqrt n * |d| * |axis n ⬝ᵥ x| := by
      rw [axis_apply,diagProj,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [v,dotProduct,← Finset.mul_sum,abs_mul]
      field_simp
    unfold g
    simp_rw [hh]
    rw [avg_mul,avg_mul]
    unfold absoluteProjection avg
    ring
  rw [← he,← avg_const n |d|,← avg_add (good_cont hc) (good_cont continuous_const)]
  refine avg_mono (good_cont (intensity_cont _ _)) (good_cont (hc.add continuous_const)) ?_
  intro x hx
  have hi (i : Fin n) : L P i x ≤ (g x + |d|) / n := by
    have hr : off P i = (fun _ => -(d/n)) + Pi.single i (d/n) := by
      ext j
      by_cases hij : i = j
      · subst j; simp [off]
      simp [off,hij,Ne.symm hij,h i j]
    have hh : ((fun _ => -(d/n)) : V n) ⬝ᵥ x = -(v ⬝ᵥ x)/n := by
      simp only [dotProduct,v,← Finset.mul_sum]; ring
    rw [L,hr,add_dotProduct,single_dotProduct,hh]
    have hh' := abs_add_le (-(v ⬝ᵥ x)/n) (d/n * x i)
    rw [abs_mul,abs_div,abs_div,abs_neg,Nat.abs_cast] at hh'
    have hl := mul_le_of_le_one_right (show 0 ≤ |d|/n by positivity) (hx i)
    unfold g
    rw [add_div,mul_div_assoc]
    linarith [show 0 ≤ |d|/n by positivity]
  rw [intensity,show (∑ i : (Finset.univ : Finset (Fin n)), L P i x) =
    ∑ i, L P i x from Finset.sum_attach _ (fun i => L P i x)]
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end Diagonal.Transition.Crossing
