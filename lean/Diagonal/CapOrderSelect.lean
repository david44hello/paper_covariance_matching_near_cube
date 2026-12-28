-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderShift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Envelope (rowLen shiftMean hit identityFrame perturb)
open Crossing (total diagSum)

def err (A : Frame n) := mat A * (mat A)ᵀ - 1

def sumDiag (A : Frame n) := ∑ i, |err A i i|

def closeRows (P : Sq n) (r : ℝ) := Finset.univ.filter (fun i => rowLen P i ≤ r)

/-- Exceptional rows after column reorientation, at a fixed cutoff. -/
def Axes : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∃ η K : ℝ, 0 < η ∧
    ∀ {m : ℕ}, 0 < m → ∀ A : Frame m,
      (∀ i j, |err A i j| ≤ η) → ε ≤ hit (identityFrame m) A →
      ∃ B : Frame m, reference B = reference A ∧
        Match.rows (mat B - 1) ≤ K + total (mat B - 1) (closeRows (mat B - 1) r)

theorem select_weight {α : Type*} (s : Finset α) (g : α → ℝ) (w : ℝ)
    (h : ∀ i ∈ s, g i ≤ 1) (hs : w ≤ ∑ i ∈ s, g i) (hw : 0 ≤ w) :
    ∃ t ⊆ s, w ≤ ∑ i ∈ t, g i ∧ (∑ i ∈ t, g i) ≤ w+1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,hs,by simp;linarith⟩
  | @insert i s hi ih =>
    by_cases ht : w ≤ ∑ j ∈ s, g j
    · obtain ⟨t,ht',hx⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) ht
      exact ⟨t,ht'.trans (Finset.subset_insert _ _),hx⟩
    exact ⟨_,Finset.Subset.refl _,hs,by
      rw [Finset.sum_insert hi]; linarith [h i (Finset.mem_insert_self i s)]⟩

theorem diag_estimate (A : Frame n) (i : Fin n) :
    |(mat A - 1) i i| ≤ |err A i i| + rowLen (mat A - 1) i ^ 2 := by
  let P := mat A - 1
  have h : err A i i = rowLen P i ^ 2 + 2*P i i := by
    have hh : mat A = P + 1 := (sub_add_cancel _ _).symm
    unfold err
    rw [hh, Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,Matrix.sub_apply,Matrix.add_apply,Matrix.add_apply,
      Matrix.add_apply,Matrix.mul_apply]
    rw [rowLen,Real.sq_sqrt (by positivity)]
    simp only [Matrix.transpose_apply,sq]
    ring
  change |P i i| ≤ |err A i i| + rowLen P i ^ 2
  rw [abs_le]
  constructor <;> linarith [le_abs_self (err A i i),neg_le_abs (err A i i),
    sq_nonneg (rowLen P i)]

theorem diag_sum (A : Frame n) (I : Finset (Fin n)) {r : ℝ}
    (hr : ∀ i ∈ I, rowLen (mat A-1) i ≤ r) :
    diagSum (mat A - 1) I ≤ sumDiag A + r * total (mat A-1) I := by
  have h := Finset.sum_le_sum (s:=I) fun i hi => (diag_estimate A i).trans
    (add_le_add le_rfl (show rowLen (mat A-1) i ^ 2 ≤ r * rowLen (mat A-1) i by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hr i hi) (Real.sqrt_nonneg _)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  exact h.trans (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ I) (fun _ _ _ => abs_nonneg _)) le_rfl)

theorem perturb_eq (A : Frame n) : perturb (identityFrame n) A = mat A - 1 := by
  have h : mat (identityFrame n).symm = 1 := by
    change LinearMap.toMatrix' (LinearMap.id : V n →ₗ[ℝ] V n) = _
    simp
  rw [perturb,h,Matrix.one_mul]

theorem finite_cross (K ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → ∀ (A : Frame m) (I : Finset (Fin m)),
      total (mat A - 1) I ≤ K → (∀ i ∈ I, rowLen (mat A - 1) i ≤ r) → sumDiag A ≤ r →
      hit (identityFrame m) A ≤ shiftMean (Envelope.erase (mat A - 1) I) + ε := by
  by_contra! hh
  let r (j : ℕ) := 1 / ((j:ℝ)+1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  choose m hm A I hK hrow hD hbad using fun j => hh (r j) (hr j) j
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  have htop : Envelope.Goes m := tendsto_atTop_mono hm tendsto_id
  have hreg : Envelope.Regular (N:=m) (fun j => perturb (identityFrame (m j)) (A j)) I := by
    simp_rw [perturb_eq]
    refine ⟨⟨K,Eventually.of_forall hK⟩, fun δ hδ => ?_, ?_⟩
    · filter_upwards [ht.eventually_le_const hδ] with j hj i hi
      exact (hrow j i hi).trans hj
    · have h := ht.add (ht.mul_const K)
      rw [zero_mul,add_zero] at h
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      · exact Eventually.of_forall fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      · exact Eventually.of_forall fun j => (diag_sum (A j) (I j) (hrow j)).trans
          (add_le_add (hD j) (mul_le_mul_of_nonneg_left (hK j) (hr j).le))
  obtain ⟨j,hj⟩ := (Crossing.crossings m htop (fun j => identityFrame (m j)) A I hreg ε hε).exists
  have h := hj.1
  rw [perturb_eq] at h
  exact (hbad j).not_ge h

end Diagonal.Transition.CapOrder
