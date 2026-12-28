-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PoincareApplicationCutoff
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.PoincareApplication
open Affinity Paths
variable {n : ℕ} {f : Density n} {P R : ℝ}

/-! Paths.Op controls the raw second moment on a scaled Euclidean ball.
Recover the homogeneous estimate before subtracting the squared mean. -/

theorem raw_bound (hr : 0 < R) (h : Paths.Op f R) (v : V n) :
    (∫ x, L v x ^ 2 * f x) ≤ R ^ 2 * N v ^ 2 := by
  rcases (nnn v).eq_or_lt with hv | hv
  · have he : v = 0 := funext fun j =>
      abs_nonpos_iff.mp ((coord_N v j).trans hv.ge)
    simp [he,L,N]
  let a := (N v * R)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have h1 : N (fun i => a * v i) * R ≤ 1 := by
    rw [N_mult,abs_of_pos ha,mul_assoc,inv_mul_cancel₀ (by positivity : N v * R ≠ 0)]
  have hs := h _ h1
  simp only [Paths.avg,L_mult,mul_pow,mul_assoc,integral_const_mul] at hs
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  refine hs.trans_eq ?_
  unfold a
  field_simp

theorem cube_operator (hf : IsLaw f) (ho : OnCube f) (hr : 0 < R)
    (h : Paths.Op f R) : Operator f R := by
  intro v
  refine ⟨compact_int hf ho (by unfold L; fun_prop),?_⟩
  obtain ⟨hi,he⟩ := L_int hf ho v
  have hj : Integrable (fun x => L v x ^ 2 * f x) :=
    compact_int hf ho (by unfold L; fun_prop)
  have hx (x : V n) : L v (x - mean f) ^ 2 * f x =
      L v x ^ 2 * f x - (2 * L v (mean f)) * (L v x * f x) + L v (mean f) ^ 2 * f x := by
    rw [L_sub]; ring
  simp_rw [hx]
  have hi' : Integrable (fun x => L v x ^ 2 * f x - (2 * L v (mean f)) * (L v x * f x)) :=
    hj.sub (hi.const_mul _)
  rw [integral_add hi' (hf.integrable.const_mul _),
    integral_sub hj (hi.const_mul _),integral_const_mul,integral_const_mul,he,hf.mass]
  linarith only [raw_bound hr h v,sq_nonneg (L v (mean f))]

/-- The compact application, with the same constant as the outside theorem. -/
theorem paths (hp : Poincare P) : Paths.Lifting.Poincare P := by
  intro m g hg ho R hR h F G hF hG hd
  have hr : 0 < R := zero_lt_one.trans_le hR
  exact finite_energy hp hg hr (cube_operator hg ho hr h) hF hG hd
    (compact_int hg ho hF.continuous) (compact_int hg ho (hF.continuous.pow 2))
    (compact_int hg ho (hG.pow 2))

end Diagonal.PoincareApplication
