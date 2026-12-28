-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderSelect

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Envelope (rowLen)
theorem extend_perm {α : Type*} (s : Finset α) (f : α → α) (h : InjOn f s) :
    ∃ σ : Equiv.Perm α, ∀ i ∈ s, σ i = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hs⟩ := ih (h.mono (by exact_mod_cast Finset.subset_insert i s))
    refine ⟨σ.trans (Equiv.swap (σ i) (f i)),?_⟩
    intro j hj
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Equiv.swap_apply_left _ _
    have hj' : j ≠ i := by rintro rfl; contradiction
    rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hj') (by
      rw [hs j hj]
      exact fun he => hj' (h (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) he))]
    exact hs j hj

def col (σ : Equiv.Perm (Fin n)) (e : V n) (he : ∀ i, |e i| = 1) : Frame n where
  toFun x i := e (σ.symm i) * x (σ.symm i)
  invFun x i := e i * x (σ i)
  left_inv x := by
    ext i
    simp only [Equiv.symm_apply_apply,← mul_assoc,← sq,← sq_abs (e i),he,one_pow,one_mul]
  right_inv x := by
    ext i
    simp only [Equiv.apply_symm_apply,← mul_assoc]
    rw [← sq,← sq_abs,he,one_pow,one_mul]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp;ring

theorem reorder (A : Frame n) (σ : Equiv.Perm (Fin n)) :
    ∃ B : Frame n, reference B = reference A ∧ ∀ i, mat B i i = |mat A i (σ i)| := by
  let e := fun i => if 0 ≤ mat A i (σ i) then (1:ℝ) else -1
  have he (i) : |e i| = 1 := by unfold e;split <;> norm_num
  let P := col σ e he
  have him : P '' Q n = Q n := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      change |e (σ.symm i) * y (σ.symm i)| ≤ 1
      rw [abs_mul,he,one_mul]
      exact hy _
    intro hx
    refine ⟨P.symm x,?_,P.apply_symm_apply _⟩
    intro i
    change |e i * x (σ i)| ≤ 1
    rw [abs_mul,he,one_mul]
    exact hx _
  refine ⟨P.trans A,?_,?_⟩
  · rw [reference,reference]
    change uniform ((A ∘ P) '' Q n) = _
    have hh : A '' (P '' Q n) = (A ∘ P) '' Q n := Set.image_image A P (Q n)
    rw [← hh,him]
  intro i
  let u : V n := Pi.single i 1
  have h (B : Frame n) : B u i = mat B i i := by
    rw [LogConcaveEntropy278.Affine.mat_apply]
    simp [u,Pi.single_apply,mul_ite]
  have hv : P u = Pi.single (σ i) (e i) := by
    ext j
    obtain ⟨l,rfl⟩ := σ.surjective j
    change e (σ.symm (σ l)) * u (σ.symm (σ l)) = _
    simp [u,Pi.single_apply]
    split <;> simp_all
  rw [← h,LinearEquiv.trans_apply,hv,LogConcaveEntropy278.Affine.mat_apply]
  simp [Pi.single_apply,mul_ite]
  unfold e
  split
  · symm; rw [abs_of_nonneg (by assumption),mul_one]
  · rw [abs_of_neg (by linarith)]; ring

theorem row_sq (A : Frame n) (i : Fin n) :
    rowLen (mat A - 1) i^2 = 2 + err A i i - 2*mat A i i := by
  have h (j : Fin n) : (mat A-1) i j ^2 =
      mat A i j * mat A i j + (if i=j then 1 - 2*mat A i j else 0) := by
    by_cases he : i=j <;> simp [he] <;> ring
  rw [rowLen, Real.sq_sqrt (by positivity), err, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.transpose_apply]
  ring


theorem distinct_cols {A : Frame n} {η : ℝ} (he : ∀ i j, |err A i j| ≤ η)
    (hη : η ≤ 1/100) (i j k : Fin n) (hi : 9/10 ≤ |mat A i k|) (hj : 9/10 ≤ |mat A j k|) :
    i = j := by
  by_contra h
  have hm (i j : Fin n) : |(∑ l, mat A i l * mat A j l) - (1:Sq n) i j| ≤ η := he i j
  have h1 := hm i i
  have h2 := hm j j
  have h3 := hm i j
  rw [Matrix.one_apply_eq,abs_le] at h1 h2
  rw [Matrix.one_apply_ne h,abs_le] at h3
  have hp : (mat A i k + mat A j k)^2 ≤ 21/10 := by
    refine (Finset.single_le_sum (f:=fun l => (mat A i l + mat A j l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_
    simp only [add_sq,Finset.sum_add_distrib, mul_assoc (2:ℝ),← Finset.mul_sum]
    simp only [sq]
    linarith
  have hn : (mat A i k - mat A j k)^2 ≤ 21/10 := by
    refine (Finset.single_le_sum (f:=fun l => (mat A i l - mat A j l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc (2:ℝ),← Finset.mul_sum]
    simp only [sq]
    linarith
  rcases le_abs.mp hi with hi|hi <;> rcases le_abs.mp hj with hj|hj <;> nlinarith

theorem row_bdd {A : Frame n} {η : ℝ} (he : ∀ i j, |err A i j| ≤ η)
    (hη : η ≤ 1/100) (i : Fin n) : rowLen (mat A-1) i ≤ 3 := by
  have h : |(∑ l, mat A i l ^ 2) - 1| ≤ η := by
    simpa [err,Matrix.mul_apply,sq] using he i i
  have h1 : mat A i i ^ 2 ≤ 1 + η :=
    (Finset.single_le_sum (f:=fun l => mat A i l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by linarith [(abs_le.mp h).2])
  have h2 := row_sq A i
  have : -2 ≤ mat A i i := by nlinarith [sq_nonneg (mat A i i + 2)]
  apply le_of_sq_le_sq _ (by norm_num)
  linarith [(abs_le.mp (he i i)).2]

end Diagonal.Transition.CapOrder
