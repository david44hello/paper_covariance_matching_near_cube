-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZero

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat transform mat_apply integral_mul_transform)

theorem mat_act (A : Frame n) (x : V n) : mat A *ᵥ x = A x := by
  ext i
  exact (mat_apply A x i).symm

theorem perturb_act (T A : Frame n) (x : V n) (i : Fin n) :
    x i + perturb T A i ⬝ᵥ x = T.symm (A x) i := by
  change (x + perturb T A *ᵥ x) i = _
  rw [perturb,sub_mulVec,one_mulVec,← mulVec_mulVec,mat_act,mat_act]
  simp

theorem hit_eq (T A : Frame n) :
    hit T A = avg (zero (perturb T A) Finset.univ) := by
  let g := (T '' Q n).indicator (fun _ => (1:ℝ))
  have he (x : V n) : g (A x + 0) = zero (perturb T A) Finset.univ x := by
    have hm : A x ∈ T '' Q n ↔ T.symm (A x) ∈ Q n :=
      ⟨by rintro ⟨z,hz,h⟩; rw [← h,T.symm_apply_apply]; exact hz,
        fun h => ⟨_,h,T.apply_symm_apply _⟩⟩
    have he' : A x ∈ T '' Q n ↔ count (perturb T A) Finset.univ x = 0 := by
      rw [hm,no_cross]
      simp [Q,perturb_act]
    by_cases hx : A x ∈ T '' Q n
    · simp [g, hx, zero,flag,he'.mp hx]
    · simp [g, hx, zero,flag,mt he'.mpr hx]
  have h := integral_mul_transform A 0 (cube n) g
  simp_rw [he,← reference_transform] at h
  rw [hit,← integral_indicator (img_meas T),avg,← h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ T '' Q n <;> simp [g,hx]

theorem hit_le (T A : Frame n) (I : Finset (Fin n)) :
    hit T A ≤ avg (zero (perturb T A) I) := by
  rw [hit_eq]
  refine avg_mono (zero_good _ _) (zero_good _ _) fun x _ => flag_le ?_
  rw [no_cross,no_cross]
  exact fun h i _ => h i (Finset.mem_univ _)

/-- The §14 crossing result in exactly the interface used in §16. -/
theorem crossings : Envelope.Crossings := by
  intro N _ T A I hr δ hδ
  filter_upwards [Metric.tendsto_nhds.mp (transition_zero hr) δ hδ] with i hi
  dsimp only
  rw [Real.dist_eq,sub_zero,abs_lt] at hi
  constructor
  · exact (hit_le (T i) (A i) (I i)).trans (by linarith only [hi.2])
  · intro h
    rw [h] at hi
    rw [hit_eq,h]
    linarith only [hi.1]

theorem hit_limit {N : Dims} (T A : ∀ i, Frame (N i))
    (hr : Regular (N := N) (fun i => perturb (T i) (A i)) (fun _ => Finset.univ))
    {b : ℝ} (h : Tendsto (fun i => shiftMean (Envelope.erase (perturb (T i) (A i))
      Finset.univ)) atTop (𝓝 b)) :
    Tendsto (fun i => hit (T i) (A i)) atTop (𝓝 b) := by
  simp_rw [hit_eq]
  simpa only [sub_add_cancel,zero_add] using (transition_zero hr).add h

end Diagonal.Transition.Crossing
