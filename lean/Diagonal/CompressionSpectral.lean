-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompressionGram
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Compression
open Envelope Matrix
open scoped Matrix.Norms.Frobenius
variable {n r k : ℕ} {ε : ℝ}

/-! Keep the eigenvalues exceeding ε². The nonzero columns of the
resulting factor are indexed by a subset of a single fixed finite type. -/

def high (s : Finset (Fin n)) (l : V n) : V n := fun i => if i ∈ s then l i else 0

theorem factor_high (U : Sq n) (l : V n) (hl : ∀ i, 0 ≤ l i)
    (s : Finset (Fin n)) (hs : s.card ≤ r) :
    ∃ X : Factor n r, X * Xᵀ = U * diagonal (high s l) * Uᵀ := by
  classical
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let a (i : Fin n) (j : ↥s) := U i j * Real.sqrt (l j)
  let X : Factor n r := Matrix.of fun i => Function.extend e (a i) (fun _ => 0)
  refine ⟨X,?_⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Matrix.mul_diagonal]
  have hsum : (∑ u : Fin r, X i u * X j u) = ∑ u ∈ s, U i u * l u * U j u := by
    rw [← Finset.sum_coe_sort s]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro u hu
      change ¬ ∃ t, e t = u at hu
      simp only [X,Matrix.of_apply,Function.extend_apply' _ _ _ hu,zero_mul]
    intro u
    simp only [X,Matrix.of_apply,e.injective.extend_apply,a]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hl u)]
    ring
  rw [hsum]
  simp only [high,mul_ite,ite_mul,mul_zero,zero_mul,← Finset.sum_filter]
  simp

theorem truncate {A : Sq n} (hA : A.PosSemidef) (ht : A.trace ≤ 1)
    (hp : 0 < ε) (hr : 1 / ε ^ 2 ≤ (r : ℝ)) :
    ∃ X : Factor n r, ‖X‖ ≤ 1 ∧ ‖A - X * Xᵀ‖ ≤ ε := by
  obtain ⟨U,l,hU,hu,hd,hl,htr⟩ := psd_eigenbasis hA
  let s := Finset.univ.filter fun i => ε ^ 2 < l i
  have htotal : (∑ i, l i) ≤ 1 := htr.trans_le ht
  have hsmall : ∑ i ∈ s, l i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hl i)).trans htotal
  have hs : s.card ≤ r := by
    have h := (Finset.sum_le_sum (s := s) (f := fun _ => ε ^ 2) (g := l)
      (fun i hi => (Finset.mem_filter.mp hi).2.le)).trans hsmall
    rw [Finset.sum_const,nsmul_eq_mul] at h
    have h' := ((le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr h).trans hr
    exact_mod_cast h'
  obtain ⟨X,hX⟩ := factor_high U l hl s hs
  let d := high s l
  have he (i) : 0 ≤ d i ∧ d i ≤ l i ∧ l i - d i ≤ ε ^ 2 := by
    by_cases hi : i ∈ s
    · simp [d,high,hi,hl i,sq_nonneg]
    have h : l i ≤ ε ^ 2 := le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    simp [d,high,hi,hl i,h]
  refine ⟨X,?_,?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [← trace_gram,hX,trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal,one_pow]
    exact (Finset.sum_le_sum fun i _ => (he i).2.1).trans htotal
  have hs' : (A - X * Xᵀ)ᵀ = A - X * Xᵀ := by
    rw [transpose_sub,transpose_mul,transpose_transpose,(isHermitian_iff_isSymm.mp hA.1).eq]
  have hm : (A - X * Xᵀ) * U = U * diagonal (l - d) := by
    rw [Matrix.sub_mul,hd,hX,Matrix.mul_assoc _ Uᵀ U,hu,Matrix.mul_one,
      ← Matrix.mul_sub,diagonal_sub]
    rfl
  apply le_of_sq_le_sq _ hp.le
  rw [frob_diag hs' hU hu hm]
  calc
    _ ≤ ∑ i, ε ^ 2 * l i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply,pow_two]
      exact mul_le_mul (he i).2.2 (sub_le_self _ (he i).1) (sub_nonneg.mpr (he i).2.1)
        (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) htotal

end Diagonal.Compression
