-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs

@[expose] public section
noncomputable section
open Set Matrix
open scoped RealInnerProductSpace

namespace Diagonal.Prediction
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Past (i : Fin n) := {j : Fin n // j < i}
abbrev Coeff (n : ℕ) := (i : Fin n) → Past i → ℝ

def fitted (X : Fin n → H) (a : Coeff n) (i : Fin n) : H :=
  ∑ j : Past i, a i j • X j.val

def residual (X : Fin n → H) (a : Coeff n) (i : Fin n) := X i - fitted X a i

def Orthogonal (X : Fin n → H) (a : Coeff n) : Prop :=
  ∀ i j, j < i → ⟪residual X a i, X j⟫ = 0

/-- Regress each coordinate on the preceding coordinates, allowing
an arbitrary singular Gram matrix and an arbitrary ambient Hilbert space. -/
theorem choose_coeff (X : Fin n → H) : ∃ a, Orthogonal X a := by
  have aux (i : Fin n) : ∃ b : Past i → ℝ,
      ∀ j, j < i → ⟪X i - ∑ k : Past i, b k • X k.val, X j⟫ = 0 := by
    let V := fun j : Past i => X j.val
    let S := Submodule.span ℝ (Set.range V)
    have : FiniteDimensional ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range V)
    have hp : S.starProjection (X i) ∈ S := (S.orthogonalProjectionOnto (X i)).property
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := V)).mp hp
    refine ⟨b,fun j hj => ?_⟩
    change ⟪X i - ∑ k, b k • V k, X j⟫ = 0
    rw [hb]
    exact (S.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal _)
      _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  choose a ha using aux
  exact ⟨a,ha⟩

variable {X : Fin n → H} {a : Coeff n}

theorem Orthogonal.cross (h : Orthogonal X a) {i j : Fin n} (hj : j ≤ i) :
    ⟪residual X a i, fitted X a j⟫ = 0 := by
  rw [fitted,inner_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [real_inner_smul_right,h i k.val (k.property.trans_le hj),mul_zero]

theorem Orthogonal.self (h : Orthogonal X a) (i : Fin n) :
    ⟪X i, fitted X a i⟫ = ‖fitted X a i‖^2 := by
  have hc := h.cross (le_refl i)
  rw [residual,inner_sub_left,real_inner_self_eq_norm_sq] at hc
  exact sub_eq_zero.mp hc

theorem Orthogonal.pythagoras (h : Orthogonal X a) (i : Fin n) :
    ‖residual X a i‖^2 + ‖fitted X a i‖^2 = ‖X i‖^2 := by
  rw [residual,norm_sub_sq_real,h.self]
  ring

theorem Orthogonal.residual_pair (h : Orthogonal X a) (i j : Fin n) (hij : i ≠ j) :
    ⟪residual X a i, residual X a j⟫ = 0 := by
  have aux (k l : Fin n) (hl : l < k) : ⟪residual X a k, residual X a l⟫ = 0 := by
    change ⟪residual X a k, X l - fitted X a l⟫ = 0
    rw [inner_sub_right,h k l hl,h.cross hl.le,sub_zero]
  rcases hij.lt_or_gt with h'|h'
  · rw [real_inner_comm]; exact aux j i h'
  exact aux i j h'

/-- A finite Bessel estimate for an orthogonal system of norms at most one. -/
theorem bessel (R : Fin n → H) (ho : ∀ i j, i ≠ j → ⟪R i, R j⟫ = 0)
    (hr : ∀ i, ‖R i‖^2 ≤ 1) (y : H) : ∑ i, ⟪R i, y⟫^2 ≤ ‖y‖^2 := by
  let z := ∑ i, ⟪R i, y⟫ • R i
  have he : ⟪z,y⟫ = ∑ i, ⟪R i,y⟫^2 := by
    simp only [z,sum_inner,real_inner_smul_left,sq]
  have hi (i) : ⟪R i,z⟫ = ⟪R i,y⟫ * ‖R i‖^2 := by
    unfold z
    rw [inner_sum,Finset.sum_eq_single i]
    · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    · intro j _ hj
      rw [real_inner_smul_right,ho i j (Ne.symm hj),mul_zero]
    · simp
  have hb : ‖z‖^2 ≤ ∑ i, ⟪R i,y⟫^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i, ⟪R i,y⟫ • R i,z⟫ ≤ _
    rw [sum_inner]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left,hi,← mul_assoc,← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (hr i)
  have hh := sq_nonneg ‖z-y‖
  rw [norm_sub_sq_real,he] at hh
  linarith only [hb,hh]

end Diagonal.Prediction
