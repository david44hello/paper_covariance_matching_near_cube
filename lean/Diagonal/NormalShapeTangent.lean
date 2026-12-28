-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Mixture

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape.NormalShape
open GaussianRows Envelope

variable {k : ℕ} {t r : ℝ}

/-- Apply the linear lower bound to the half-exponential, then complete a square. -/
theorem exp_shift (z : ℝ) (hr : 0 ≤ r) :
    (1 + r) * z ≤ Real.exp z - 1 + r^2 := by
  have he : Real.exp z = Real.exp (z/2)^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [he]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z/2))
    (show 0 ≤ 1 + r by positivity)
  nlinarith only [h, sq_nonneg (Real.exp (z/2) - (1 + r))]

/-- A perturbed tangent inequality. The cost of the linear term in x − y
is quadratic in its coefficient, with an integrable Gaussian weight. -/
theorem tangent_shift (t x y : ℝ) (hr : 0 ≤ r) :
    r * t * (x - y) ≤
      (Real.exp (-t * y) + t * (y * Real.exp (-t * x))) -
      (Real.exp (-t * x) + t * (x * Real.exp (-t * x))) + r^2 * Real.exp (t * x) := by
  have h := mul_le_mul_of_nonneg_left
    (exp_shift (t * (x - y)) (mul_nonneg hr (Real.exp_pos (t * x)).le))
    (Real.exp_pos (-t * x)).le
  have hw : Real.exp (-t * x) * Real.exp (t * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hv : Real.exp (-t * x) * Real.exp (t * (x - y)) = Real.exp (-t * y) := by
    rw [← Real.exp_add, show -t * x + t * (x-y) = -t * y by ring]
  linear_combination h + (r^2 * Real.exp (t*x) - r*t*(x-y)) * hw + hv

theorem exp_abs_bound (x t : ℝ) :
    Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp (-t * x) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem coord_mgf (a : Fin k) (t : ℝ) :
    (∫ g : V k, Real.exp (t * g a) ∂normalVec k) = Real.exp (t^2/2) := by
  rw [coord_integral a (fun x => Real.exp (t*x)) (by fun_prop)]
  change mgf (fun x => x) (gaussianReal 0 1) t = _
  simp [mgf_fun_id_gaussianReal]

theorem coord_mgf_integrable (a : Fin k) (t : ℝ) :
    Integrable (fun g : V k => Real.exp (t * g a)) (normalVec k) :=
  Integrable.of_integral_ne_zero (by rw [coord_mgf]; exact (Real.exp_pos _).ne')

/-- The excess Laplace integral controls the loss in the unweighted mean
whenever the tilted mean has the §15 upper bound. -/
theorem mean_gap (a : Fin k) {b : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    {Y : V k → ℝ} (hc : Continuous Y) (hy : Integrable Y (normalVec k))
    (hpos : ∀ g, 0 ≤ Y g)
    (hY : (∫ g, Y g * tilt (b / (2 * Real.sqrt 3)) a g ∂normalVec k) ≤
      mStar (b / (2 * Real.sqrt 3))) :
    let t := b / (2 * Real.sqrt 3)
    r * t * (mStar 0 - ∫ g, Y g ∂normalVec k) ≤
      (∫ g, Real.exp (-t * Y g) ∂normalVec k) - Phi b + r^2 * (2 * Real.exp (t^2/2)) := by
  intro t
  have ht : 0 ≤ t := by unfold t; positivity
  have hx := (coord_integrable a).abs
  have hx' := tilt_integrable a ht hx
  have hy' := tilt_integrable a ht hy
  have hi : Integrable (tilt t a) (normalVec k) := by
    simpa only [one_mul] using tilt_integrable a ht (integrable_const (1 : ℝ))
  have hl : Integrable (fun g => Real.exp (-t * Y g)) (normalVec k) := by
    exact bounded_integrable (by fun_prop) (fun _ => (Real.exp_pos _).le)
      (fun g => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hpos g)))
  have hplus := coord_mgf_integrable a t
  have hminus := coord_mgf_integrable a (-t)
  have hφ : (∫ g, tilt t a g ∂normalVec k) = Phi b :=
    coord_integral a (fun x => Real.exp (-t * |x|)) (by fun_prop)
  have hm : (∫ g, |g a| * tilt t a g ∂normalVec k) = mStar t :=
    coord_integral a (fun x => |x| * Real.exp (-t * |x|)) (by fun_prop)
  have hm0 : (∫ g : V k, |g a| ∂normalVec k) = mStar 0 := by
    simpa [mStar] using coord_integral a (fun x => |x|) (by fun_prop)
  have hL := hl.add (hy'.const_mul t)
  have hT := hi.add (hx'.const_mul t)
  have hD := hL.sub hT
  have hM := (hplus.add hminus).const_mul (r^2)
  have h := integral_mono ((hx.sub hy).const_mul (r*t)) (hD.add hM) (by
        intro g
        exact (tangent_shift t |g a| (Y g) hr).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (exp_abs_bound (g a) t) (sq_nonneg _))))
  rw [integral_const_mul, integral_sub' hx hy, hm0, integral_add' hD hM,
    integral_sub' hL hT,
    integral_add' hl (hy'.const_mul t), integral_add' hi (hx'.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add' hplus hminus, coord_mgf, coord_mgf, neg_sq, hφ, hm] at h
  change (∫ g, Y g * tilt t a g ∂normalVec k) ≤ mStar t at hY
  linarith only [h, mul_le_mul_of_nonneg_left hY ht]

end Diagonal.Shape.NormalShape
