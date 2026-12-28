-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Prediction
public import Diagonal.EnvelopeDet

@[expose] public section
noncomputable section
open Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Diagonal.Prediction
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Fin n → H} {a : Coeff n}

def deviation (X : Fin n → H) (i : Fin n) := 3*‖X i‖^2-1

theorem cross_sum (h : Orthogonal X a) (hx : ∀ i, ‖X i‖^2 ≤ 1) :
    ∑ i, ∑ j, ⟪residual X a i, fitted X a j⟫^2 ≤ ∑ i, ‖fitted X a i‖^2 := by
  rw [Finset.sum_comm]
  have hr (i) : ‖residual X a i‖^2 ≤ 1 := by
    linarith only [h.pythagoras i, hx i,sq_nonneg ‖fitted X a i‖]
  exact Finset.sum_le_sum fun i _ => bessel _ h.residual_pair hr _

theorem diagonal_error (h : Orthogonal X a) (hx : ∀ i, ‖X i‖^2 ≤ 1) (i : Fin n) :
    (3*‖residual X a i‖^2-1)^2 ≤ 2 * deviation X i ^ 2 + 18 * ‖fitted X a i‖^2 := by
  have hp : ‖fitted X a i‖^2 ≤ 1 := by
    linarith only [h.pythagoras i, hx i,sq_nonneg ‖residual X a i‖]
  have he : 3*‖residual X a i‖^2-1 = deviation X i - 3*‖fitted X a i‖^2 := by
    unfold deviation
    linarith only [h.pythagoras i]
  rw [he]
  linarith only [sq_nonneg (deviation X i + 3*‖fitted X a i‖^2),
    mul_le_of_le_one_right (sq_nonneg ‖fitted X a i‖) hp]

theorem gram_error (h : Orthogonal X a) (hx : ∀ i, ‖X i‖^2 ≤ 1) :
    ‖(3:ℝ) • gram ℝ X - 1 - (3:ℝ) • gram ℝ (fitted X a)‖^2 ≤
      6 * (∑ i, deviation X i ^ 2) + 108 * (∑ i, ‖fitted X a i‖^2) := by
  let A := (3:ℝ) • gram ℝ X - 1 - (3:ℝ) • gram ℝ (fitted X a)
  let c := fun i j => ⟪residual X a i, fitted X a j⟫
  let d := fun i => 3*‖residual X a i‖^2 - 1
  have he (i j : Fin n) : A i j = 3*c i j + 3*c j i + (if i = j then d i else 0) := by
    have hr : 3*⟪residual X a i, residual X a j⟫ - (1:Sq n) i j =
        (if i = j then d i else 0) := by
      by_cases hij : i = j
      · subst j; simp [d]
      · simp [hij,h.residual_pair i j hij]
    rw [← hr]
    unfold A c
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,gram_apply]
    rw [real_inner_comm (fitted X a i) (residual X a j)]
    simp only [residual,inner_sub_left,inner_sub_right]
    ring
  have hi (i j : Fin n) : A i j ^ 2 ≤ 27 * c i j ^ 2 + 27 * c j i ^ 2 +
      (if i = j then 3*d i ^ 2 else 0) := by
    rw [he]
    have hr (x y z : ℝ) : (3*x+3*y+z)^2 ≤ 27*x^2+27*y^2+3*z^2 := by
      linarith only [sq_nonneg (3*x-3*y),sq_nonneg (3*x-z),sq_nonneg (3*y-z)]
    simpa only [ite_pow,zero_pow (by decide : 2 ≠ 0),mul_ite,mul_zero] using
      hr (c i j) (c j i) (if i = j then d i else 0)
  have h1 : (∑ i, ∑ j, c i j ^ 2) ≤ ∑ i, ‖fitted X a i‖^2 := cross_sum h hx
  have h2 : (∑ i, ∑ j, c j i ^ 2) ≤ ∑ i, ‖fitted X a i‖^2 := by rw [Finset.sum_comm]; exact h1
  have h3 : (∑ i, d i ^ 2) ≤ ∑ i, (2*deviation X i ^ 2 + 18*‖fitted X a i‖^2) :=
    Finset.sum_le_sum (fun i _ => diagonal_error h hx i)
  rw [Envelope.frob_sq]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hi i j).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum] at h3 ⊢
  linarith only [h1,h2,h3]

/-- The Gram matrix of the predictions has small trace and individually
small diagonal entries after normalization. The residual error is of
square-root order in the logarithmic density bound. -/
theorem gram_approx (h : Orthogonal X a) (hx : ∀ i, ‖X i‖^2 ≤ 1) {L : ℝ}
    (hp : (3/2:ℝ) * (∑ i, ‖fitted X a i‖^2) ≤ L) (hd : ∑ i, deviation X i ^ 2 ≤ 8*L) :
    ∃ M : Sq n, M.PosSemidef ∧ M.trace ≤ 2*L ∧ (∀ i, M i i ≤ 3) ∧
      ‖(3:ℝ) • gram ℝ X - 1 - M‖^2 ≤ 120 * L := by
  refine ⟨(3:ℝ) • gram ℝ (fitted X a),(posSemidef_gram _ _).smul (by norm_num : (0:ℝ) ≤ 3),?_,?_,?_⟩
  · simp only [trace,diag_apply,Matrix.smul_apply,smul_eq_mul,gram_apply,
      real_inner_self_eq_norm_sq,← Finset.mul_sum]
    linarith only [hp]
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,gram_apply,real_inner_self_eq_norm_sq]
    linarith only [h.pythagoras i,hx i,sq_nonneg ‖residual X a i‖]
  linarith only [gram_error h hx,hp,hd]

end Diagonal.Prediction
