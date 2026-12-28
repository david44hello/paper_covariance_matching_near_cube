-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroTV
public import Diagonal.CapOrderFar
public import Diagonal.CapOrderPerm

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)
namespace Local

open CapOrder (excess excess_cont)

theorem small_excess {A : Frame n} {c : ℝ} (hc : 0 < c)
    (ht : tv (cube n) (reference A) ≤ c^2/16) (i : Fin n)
    (hi : energy (mat A i) ≤ 2) : avg (excess (mat A i)) < c := by
  let P := perturb (identityFrame n) A
  let z := zero P Finset.univ
  let f := fun x => (mat A i ⬝ᵥ x)^2
  have hf : Continuous f := by unfold f dotProduct; fun_prop
  have hf' : avg f = energy (mat A i) / 3 := Match.cube_second _
  have hz : 1 - avg z ≤ c^2/16 := by
    have h := occ_loss A
    rw [hit_eq] at h
    exact h.trans ht
  have hi' : Good (fun x => 1 - z x) := by
    simp only [Good,sub_mul,one_mul]
    exact (cube_isLaw n).integrable.sub (zero_good _ _)
  have hg : Good (fun x => 4/c * (1-z x)) := by
    simp only [Good,mul_assoc]
    exact Integrable.const_mul hi' _
  have hh : avg (excess (mat A i)) ≤ avg (fun x => c/4 * f x + 4/c * (1-z x)) := by
    have hu : Good (fun x => c/4 * f x) := good_cont (by fun_prop)
    refine avg_mono (good_cont (excess_cont _)) ?_ ?_
    · simp only [Good,add_mul]; exact Integrable.add hu hg
    intro x _
    have hn : 0 ≤ f x := sq_nonneg _
    by_cases hx : count P Finset.univ x = 0
    · have hy := (no_cross P Finset.univ x).mp hx i (Finset.mem_univ i)
      unfold P at hy
      rw [perturb_act] at hy
      change |A x i| ≤ 1 at hy
      have he : mat A i ⬝ᵥ x = A x i := congrFun (mat_act A x) i
      rw [excess,he,max_eq_left (sub_nonpos.mpr hy)]
      simp only [z,zero,flag,ite_eq_left hx,sub_self,mul_zero,add_zero]
      positivity
    simp only [z,zero,flag,ite_eq_right hx,sub_zero,mul_one,excess]
    refine max_le (by positivity) ?_
    have he := sq_nonneg (c * |mat A i ⬝ᵥ x| - 2)
    rw [sub_sq,mul_pow,sq_abs] at he
    unfold f
    apply le_of_mul_le_mul_left _ hc
    field_simp
    nlinarith
  rw [avg_add (good_cont (by fun_prop)) hg,avg_mul,avg_mul,avg_sub
    (good_cont continuous_const) (zero_good P Finset.univ),avg_const,hf'] at hh
  have he := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4/c by positivity)
  rw [show 4/c * (c^2/16) = c/4 by field_simp; ring] at he
  nlinarith

theorem mul_entry (X Y : Sq n) (i : Fin n) :
    |(X*Y) i i| ≤ rowLen X i * rowLen Yᵀ i := by
  rw [Matrix.mul_apply]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j => |X i j|) (fun j => |Y j i|)
  simp only [sq_abs,← abs_mul] at h
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

theorem pert_sq (X : Sq n) (i : Fin n) :
    rowLen (X-1) i ^ 2 = energy (X i) + 1 - 2*X i i := by
  have h (j : Fin n) : (X - 1) i j ^ 2 =
      X i j ^ 2 + (if i=j then 1-2*X i j else 0) := by
    by_cases hij : i=j <;> simp [hij]; ring
  rw [rowLen, Real.sq_sqrt (by positivity)]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,energy]
  ring

theorem row_bound {A : Frame n} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (ht : tv (cube n) (reference A) ≤ threshold η) (i : Fin n) :
    energy (mat A i) ≤ 1+η := by
  rw [energy_eq]
  linarith only [(abs_le.mp (row_unit hη hη' ht i)).2]

theorem shared_col {A : Frame n} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (ht : tv (cube n) (reference A) ≤ threshold η)
    (i j k : Fin n) (hi : 9/10 ≤ |mat A i k|) (hj : 9/10 ≤ |mat A j k|) : i = j := by
  by_contra hij
  have he := col_unit hη (by linarith) ht k
  have hh : (mat A i k)^2 + (mat A j k)^2 ≤ energy ((mat A)ᵀ k) := by
    have hx := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (mat A l k)^2)
      (Finset.subset_univ ({i,j} : Finset (Fin n))) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hij] at hx
    exact hx
  nlinarith [sq_abs (mat A i k),sq_abs (mat A j k)]

/-- Uniform smallness of every reoriented row, and of the rows and columns
of the inverse perturbation, all with the same choice of permutation. -/
theorem align {ρ : ℝ} (hp : 0 < ρ) (hp' : ρ ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {m : ℕ} (A : Frame m), tv (cube m) (reference A) ≤ τ →
      ∃ B : Frame m, reference B = reference A ∧ ∀ i,
        rowLen (mat B - 1) i ≤ ρ ∧ rowLen (mat B.symm - 1) i ≤ ρ ∧
        rowLen (mat B.symm - 1)ᵀ i ≤ ρ := by
  let d := ρ^4/10000
  let η := d/4
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/100 := by
    have hh := pow_le_one₀ hp.le hp' (n:=4)
    unfold d; linarith
  have hη : 0 < η := by unfold η; positivity
  have hu : η ≤ 1/8 := by unfold η; linarith
  have he : η ≤ ρ^2/2 := by
    have hh := pow_le_one₀ hp.le hp' (n:=2)
    unfold η d
    nlinarith [mul_le_of_le_one_right (sq_nonneg ρ) hh]
  obtain ⟨c,hc,hfar⟩ := CapOrder.excess_bound hd (by linarith)
  refine ⟨min (threshold η) (c^2/16),lt_min (threshold_pos hη) (by positivity),?_⟩
  intro m A ht
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht
  have hlarge (i : Fin m) : ∃ j, 1-4*d < |mat A i j| := by
    by_contra! hbad
    have h := row_unit hη (by linarith) ht₁ i
    have h' := row_bound hη (by linarith) ht₁ i
    exact (small_excess hc ht₂ i (by linarith)).not_ge (hfar _ h hbad)
  choose g hg using hlarge
  have hin : Function.Injective g := by
    intro i j hij
    have h := hg i
    rw [hij] at h
    exact shared_col hη hu ht₁ i j (g j) (by linarith) (by linarith [hg j])
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hin)
  obtain ⟨B,hB,hdiag⟩ := CapOrder.reorder A σ
  have hb : tv (cube m) (reference B) ≤ threshold η := by rw [hB]; exact ht₁
  have hbi := (tv_inverse B).le.trans hb
  refine ⟨B,hB,fun i => ?_⟩
  have hrow : rowLen (mat B - 1) i ≤ ρ^2/8 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pert_sq,hdiag]
    have h1 : 1-4*d ≤ |mat A i (σ i)| := (hg i).le
    have h2 := row_bound hη (by linarith) hb i
    have h3 : η + 8*d ≤ (ρ^2/8)^2 := by unfold η d; linarith [show 0 ≤ ρ^4 by positivity]
    linarith only [h1,h2,h3]
  have hcol : rowLen (mat B.symm)ᵀ i ≤ 2 := by
    change Real.sqrt (energy ((mat B.symm)ᵀ i)) ≤ _
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,(col_unit hη (by linarith) hbi i).trans (by linarith)⟩
  have hh := (mul_entry (mat B - 1) (mat B.symm) i).trans
    (mul_le_mul hrow hcol (row_nn _ _) (by positivity))
  rw [Matrix.sub_mul,mat_right,Matrix.one_mul,Matrix.sub_apply,Matrix.one_apply_eq] at hh
  refine ⟨hrow.trans (by nlinarith),?_ ,?_⟩
  · apply le_of_sq_le_sq _ hp.le
    rw [pert_sq]
    linarith only [he, (abs_le.mp hh).2,row_bound hη (by linarith) hbi i]
  · apply le_of_sq_le_sq _ hp.le
    rw [transpose_sub,transpose_one,pert_sq,transpose_apply]
    linarith only [he,(abs_le.mp hh).2,col_unit hη (by linarith) hbi i]

end Local
end Diagonal.Transition.Crossing
