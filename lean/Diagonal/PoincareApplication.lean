-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PoincareApplicationPaths
public import Diagonal.PoincareApplicationMoments
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.PoincareApplication
open Affinity
variable {n : ℕ} {f : Density n} {P : ℝ}

/-! The quadratic in §10 has been multiplied by 3 and centered in
Escape.shift. We keep all matrices, including nonsymmetric ones. -/

theorem escape_operator (hf : IsLaw f) (hc : Centered f) (hop : Escape.Op f 1) :
    Operator f 1 := by
  intro v
  rw [show mean f = 0 from hc]
  simp only [sub_zero,one_pow,Paths.N_sq]
  exact ⟨projection_square hf v,hop v⟩

def field (A : Escape.Mat n) (x : V n) : V n :=
  fun i => 3 * Escape.proj (Escape.symRow A i) x

theorem shift_smooth (A : Escape.Mat n) (f : Density n) :
    ContDiff ℝ 1 (Escape.shift A f) := by
  unfold Escape.shift Escape.form
  fun_prop

theorem shift_deriv (A : Escape.Mat n) (f : Density n) (x v : V n) :
    HasDerivAt (fun t : ℝ => Escape.shift A f (x + t • v)) (L v (field A x)) 0 := by
  have h (i : Fin n) : HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    simpa only [one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hd : HasDerivAt (fun t : ℝ => Escape.form A (x + t • v))
      (∑ i, ∑ j, A i j * (v i * x j + x i * v j)) 0 := by
    unfold Escape.form
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa only [zero_smul,add_zero] using ((h i).fun_mul (h j)).const_mul (A i j)
  have he : L v (field A x) = 3 * (∑ i, ∑ j, A i j * (v i * x j + x i * v j)) := by
    simp only [L,field,Escape.proj,Escape.symRow,mul_add,add_mul,Finset.mul_sum,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => 3 * (A i j * (x i * v j)))]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact (hd.sub_const (Escape.avg A f)).const_mul 3

theorem shift_gradient (A : Escape.Mat n) (f : Density n) (x : V n) :
    grad (Escape.shift A f) x = field A x := by
  ext i
  have h := (line_deriv (shift_smooth A f) x (Pi.single i 1)).unique
    (shift_deriv A f x (Pi.single i 1))
  simpa [grad,L,Pi.single_apply] using h

theorem shift_directional (A : Escape.Mat n) (f : Density n) :
    Directional (Escape.shift A f) (fun x => N (field A x)) := by
  intro x v hv
  rw [(shift_deriv A f x v).deriv]
  exact (Paths.abs_L _ _).trans (mul_le_of_le_one_left (Paths.nnn _) hv)

theorem field_square (hf : IsLaw f) (A : Escape.Mat n) :
    Integrable (fun x => N (field A x) ^ 2 * f x) := by
  simp only [Paths.N_sq,field,Finset.sum_mul,mul_pow,mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (projection_square hf (Escape.symRow A i)).const_mul (3 ^ 2)

theorem quadratic (hp : Poincare P) (hf : IsLaw f) (hc : Centered f)
    (hop : Escape.Op f 1) (A : Escape.Mat n) :
    Integrable (fun x => Escape.shift A f x ^ 2 * f x) ∧
    (∫ x, Escape.shift A f x ^ 2 * f x) ≤ P * Escape.energy f A := by
  have hs := shift_square hf A
  have hG : Continuous (fun x => N (field A x)) := by
    unfold N field Escape.proj
    fun_prop
  obtain ⟨hi,hz⟩ := shift_mean hf hc A
  have h := finite_energy hp hf zero_lt_one (escape_operator hf hc hop)
    (shift_smooth A f) hG (shift_directional A f) hi hs (field_square hf A)
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add,one_pow,mul_one] at h
  simp only [Paths.N_sq] at h
  exact ⟨hs,h⟩

theorem escape (hp : Poincare P) : Escape.Poincare :=
  ⟨P,hp.1,fun hf hc hop A => quadratic hp hf hc hop A⟩

/-- Supply both project interfaces from one ordinary Poincaré theorem. -/
theorem applications (hp : Poincare P) : Paths.Lifting.Poincare P ∧ Escape.Poincare :=
  ⟨paths hp,escape hp⟩

end Diagonal.PoincareApplication
