-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroFacets
public import Diagonal.CrossingZeroAlign

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)
namespace Local

def Wide (r : ℝ) : Prop := ∀ {m : ℕ} (v : V m), v ⬝ᵥ v = 1 →
    avg ({x | |v ⬝ᵥ x| ≤ r}.indicator (fun _ => 1)) ≤ 1/2

theorem wide_abs {r : ℝ} (hr : 0 < r) (hh : Wide r) (v : V n) :
    r * Real.sqrt (energy v) ≤ 2 * avg (fun x => |v ⬝ᵥ x|) := by
  let b := Real.sqrt (energy v)
  rcases (Real.sqrt_nonneg (energy v)).eq_or_lt with h|h
  · have hi : 0 ≤ avg (fun x => |v ⬝ᵥ x|) := integral_nonneg fun x =>
      mul_nonneg (abs_nonneg _) ((cube_isLaw _).nonneg x)
    rw [← h,mul_zero]; linarith
  have hp : 0 < b := h
  let u := b⁻¹ • v
  have hu : u ⬝ᵥ u = 1 := by
    rw [← energy_eq]
    unfold u
    rw [energy_smul,inv_pow,show energy v = b^2 from (energy_sq v).symm]
    field_simp
  let S := {x | |u ⬝ᵥ x| ≤ r}
  let f := S.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet S :=
    measurableSet_le (Envelope.dot_cont _).abs.measurable measurable_const
  have hf : Good f := good_bdd (measurable_const.indicator hm)
    (K:=1) (fun x => by simp [f,Set.indicator]; split <;> norm_num)
  have hv : Good (fun x => |v ⬝ᵥ x|) := good_cont (Envelope.dot_cont _).abs
  have hg : Good (fun x => r*b*f x) := by
    simp only [Good,mul_assoc]
    exact (Integrable.const_mul hf b).const_mul r
  have he : avg (fun _ : V n => r*b) ≤ avg (fun x => |v ⬝ᵥ x| + r*b*f x) := by
    refine avg_mono (good_cont continuous_const) ?_ ?_
    · simp only [Good,add_mul]; exact Integrable.add hv hg
    intro x _
    by_cases hx : x ∈ S
    · rw [show f x = 1 from indicator_of_mem hx _,mul_one]
      exact le_add_of_nonneg_left (abs_nonneg _)
    rw [show f x = 0 from indicator_of_notMem hx _,mul_zero,add_zero]
    change ¬ |u ⬝ᵥ x| ≤ r at hx
    simp only [u,smul_dotProduct,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp] at hx
    rw [mul_comm]
    exact (le_inv_mul_iff₀ hp).mp (le_of_not_ge hx)
  rw [avg_const,avg_add hv hg,avg_mul] at he
  change r*b ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left (show avg f ≤ 1/2 from hh _ hu)
    (show 0 ≤ r*b by positivity)]

theorem wide_total {r : ℝ} (hr : 0 < r) (hh : Wide r) (P : Sq n) (I : Finset (Fin n)) :
    r * total P I ≤ 4 * avg (intensity P I) + 2 * diagSum P I := by
  let g := fun (i : Fin n) (x : V n) => |P i ⬝ᵥ x|
  have hg (i) : Continuous (g i) := (dot_cont _).abs
  have hi (x : V n) (hx : x ∈ Q n) :
      ∑ i ∈ I, g i x ≤ 2 * intensity P I x + diagSum P I := by
    have hi' : intensity P I x = ∑ i ∈ I, L P i x := Finset.sum_attach _ (fun i => L P i x)
    rw [hi',diagSum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold g
    rw [split_diag]
    have ht := mul_le_of_le_one_right (abs_nonneg (P i i)) (hx i)
    have h' := abs_add_le (P i i*x i) (off P i ⬝ᵥ x)
    rw [abs_mul] at h'
    unfold L; linarith
  have hc := avg_mono
    (good_cont (continuous_finsetSum I fun i _ => hg i))
    (good_cont (f:=fun x => 2 * intensity P I x + diagSum P I) (by fun_prop)) hi
  rw [avg_sum I g (fun i _ => good_cont (hg i)),avg_add (good_cont (by fun_prop))
    (good_cont continuous_const),avg_const,avg_mul] at hc
  have h := Finset.sum_le_sum (s:=I) fun i _ => wide_abs hr hh (P i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  change r * total P I ≤ 2 * ∑ i ∈ I, avg (g i) at h
  linarith only [h,hc]

/-- The first-factorial comparison gives total row control except for
diagonal contractions. These will be charged to the inverse in pairs. -/
theorem one_side {r : ℝ} (hr : 0 < r) (hh : Wide r) (A : Frame n)
    (I : Finset (Fin n)) {K : ℝ} (hp : total (mat A-1) I ≤ K) (hk : K ≤ 1) :
    r * total (mat A-1) I ≤
      4 * tv (cube n) (reference A) + 4 * crossingConst * K^2 +
        (4*crossingConst + 2) * diagSum (mat A-1) I := by
  have h1 := hit_le (identityFrame n) A I
  rw [CapOrder.perturb_eq] at h1
  linarith only [h1,occ_loss A,wide_total hr hh (mat A-1) I,(abs_le.mp
    (relative_error (mat A-1) I hp hk)).1]

end Local
end Diagonal.Transition.Crossing
