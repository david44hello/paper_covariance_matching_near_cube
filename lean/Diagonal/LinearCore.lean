-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Euclidean test directions on the coordinate space, whose ambient Lean norm is
the sup norm. All integrals below are with respect to Lebesgue measure. -/

def dot (u x : V n) : ℝ := ∑ i, u i * x i
def len (v : V n) : ℝ := Real.sqrt (dot v v)
def proj (u : V n) (p : Density n) : ℝ := dot u (mean p)

lemma len_nonneg (v : V n) : 0 ≤ len v := Real.sqrt_nonneg _

lemma len_sq (v : V n) : len v ^ 2 = dot v v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma len_mean (p : Density n) : len (mean p) = meanNorm p := by
  simp [len, dot, meanNorm, pow_two]

lemma dot_comm (u v : V n) : dot u v = dot v u := by
  simp only [dot, mul_comm (u _) (v _)]

lemma dot_sub (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul (u v : V n) (a : ℝ) : dot u (a • v) = a * dot u v := by
  simp [dot, Finset.mul_sum, mul_left_comm]

lemma len_le_of_unit (v : V n) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u : V n, dot u u = 1 → |dot u v| ≤ b) : len v ≤ b := by
  rcases (len_nonneg v).eq_or_lt with h0 | hp
  · exact h0 ▸ hb
  have hd : dot ((len v)⁻¹ • v) ((len v)⁻¹ • v) = 1 := by
    rw [dot_smul, dot_comm, dot_smul, ← len_sq]
    field_simp
  have hv := h _ hd
  rw [dot_comm, dot_smul, ← len_sq, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hp.ne',
    abs_of_pos hp] at hv
  exact hv

lemma coord_int {p : Density n} (hp : Integrable p) (hc : OnCube p) (i : Fin n) :
    Integrable (fun x => x i * p x) := by
  refine hp.abs.mono' ((measurable_pi_apply i).aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ Q n
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx i)
  · simp [hc x hx]

lemma dot_int {p : Density n} (hp : Integrable p) (hc : OnCube p) (u : V n) :
    Integrable (fun x => dot u x * p x) := by
  simp only [dot, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => (coord_int hp hc i).const_mul _

lemma proj_eq {p : Density n} (hp : Integrable p) (hc : OnCube p) (u : V n) :
    proj u p = ∫ x, dot u x * p x := by
  simp only [proj, dot, Finset.sum_mul, mul_assoc, mean]
  rw [integral_finsetSum _ fun i _ => (coord_int hp hc i).const_mul (u i)]
  simp_rw [integral_const_mul]

lemma cube_off (n : ℕ) : OnCube (cube n) := by
  intro x hx
  simp [cube, uniform, hx]


lemma dot_bound {u : V n} (hu : dot u u = 1) (v : V n) :
    |dot u v| ≤ len v := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |u i|) (fun i => |v i|)
  simp only [sq_abs] at h
  simp only [pow_two, ← abs_mul] at h
  change _ ≤ Real.sqrt (dot u u) * Real.sqrt (dot v v) at h
  rw [hu, Real.sqrt_one, one_mul] at h
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

lemma dot_int' {p : Density n} (hp : Integrable p) (hc : OnCube p) (u v : V n) :
    Integrable (fun x => dot u x * (dot v x * p x)) :=
  dot_int (dot_int hp hc v) (by intro x hx; simp [hc x hx]) u

/-- Negative of the paper's score D. -/
def score (x : V n) : ℝ := (n : ℝ) - 3 * dot x x

lemma score_int {p : Density n} (hp : Integrable p) (hc : OnCube p) :
    Integrable (fun x => score x * p x) := by
  simp only [score, dot, sub_mul, mul_assoc, Finset.sum_mul]
  refine (hp.const_mul _).sub ((integrable_finsetSum _ fun i _ => ?_).const_mul _)
  exact coord_int (coord_int hp hc i) (by intro x hx; simp [hc x hx]) i

lemma diag_cov {p : Density n} (hp : IsLaw p) (hc : OnCube p) (i : Fin n) :
    cov p i i = (∫ x, x i * (x i * p x)) - mean p i ^ 2 := by
  have hi := coord_int hp.integrable hc i
  have hii := coord_int hi (by intro x hx; simp [hc x hx]) i
  change (∫ x, (x i - mean p i) * (x i - mean p i) * p x) = _
  have he : (fun x : V n => (x i - mean p i) * (x i - mean p i) * p x) =
      fun x => x i * (x i * p x) - (2 * mean p i) * (x i * p x) + (mean p i)^2 * p x := by
    ext; ring
  rw [he, integral_add (hii.sub' (hi.const_mul _)) (hp.integrable.const_mul _),
    integral_sub hii (hi.const_mul _), integral_const_mul, integral_const_mul, hp.mass]
  unfold mean
  ring

lemma score_law {p : Density n} (hp : IsLaw p) (hc : OnCube p) :
    (∫ x, score x * p x) = Z p - 3 * meanNorm p ^ 2 := by
  have hii (i : Fin n) := coord_int (coord_int hp.integrable hc i)
    (by intro x hx; simp [hc x hx]) i
  have he (x : V n) : score x * p x =
      n * p x - 3 * ∑ i, x i * (x i * p x) := by
    simp only [score, dot, sub_mul, mul_assoc, Finset.sum_mul]
  simp_rw [he]
  rw [integral_sub (hp.integrable.const_mul _) ((integrable_finsetSum _ fun i _ =>
    hii i).const_mul _), integral_const_mul, integral_const_mul, hp.mass,
    integral_finsetSum _ fun i _ => hii i, ← len_mean, len_sq]
  simp only [Z, Matrix.trace, Matrix.diag_apply, diag_cov hp hc, Finset.sum_sub_distrib,
    dot, pow_two]
  ring

end Linear
end Diagonal
