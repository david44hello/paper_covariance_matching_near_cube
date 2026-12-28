-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearSlices
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! From the layer estimates to the coefficient of the linear correction. -/

def remainder (t : ℝ) (v : V n) : Density n :=
  fun x => factor t v x - (1 - t) - dot v x

/-- The pure cube estimates isolated in the argument. -/
structure ProductEstimate (A : ℝ) : Prop where
  local_bound : ∀ {n : ℕ} (t : ℝ) (v : V n), t^2 + dot v v ≤ 1 →
    deviation (factor t v) ≤ A * (t^2 + dot v v) ∧
    cost (tilt t v) ≤ A * (t^2 + dot v v) ∧
    square (remainder t v) ≤ (A * (t^2 + dot v v))^2

variable {f p : Density n} {t E : ℝ} {v : V n}

lemma rem_cont (t : ℝ) (v : V n) : Continuous (remainder t v) :=
  ((factor_cont t v).sub continuous_const).sub (dot_cont v)

lemma rem_eq (t : ℝ) (v x : V n) : relative (remainder t v) x =
    tilt t v x - (1 - t) * cube n x - dot v x * cube n x := by
  simp [relative, tilt, remainder, sub_mul]

lemma rem_abs (he : 0 ≤ E) (hr : square (remainder t v) ≤ E^2) :
    (∫ x, |tilt t v x - (1-t) * cube n x - dot v x * cube n x|) ≤ E := by
  have hi := relative_L1 (rel_int (rem_cont t v)) (rel_int ((rem_cont t v).pow 2))
  simp_rw [rem_eq] at hi
  exact le_of_sq_le_sq (hi.trans hr) he

lemma rem_project (he : 0 ≤ E) (hr : square (remainder t v) ≤ E^2)
    {u : V n} (hu : dot u u = 1) :
    |proj u (tilt t v) - dot u v / 3| ≤ E := by
  have hi := cube_cauchy (F := remainder t v) (G := dot u)
    (rel_int ((rem_cont t v).pow 2)) (rel_int ((dot_cont u).pow 2))
    (dot_int (rel_int (rem_cont t v)) (rel_off _) u) (square_dot hu)
  have h : moment (dot u) (relative (remainder t v)) = proj u (tilt t v) - dot u v / 3 := by
    unfold moment
    simp_rw [rem_eq, mul_sub (dot u _), mul_left_comm (dot u _) (1-t)]
    have h1 := dot_int (rel_int (factor_cont t v)) (rel_off _) u
    have h2 := (dot_int (cube_isLaw n).integrable (cube_off n) u).const_mul (1-t)
    change Integrable (fun x => dot u x * tilt t v x) at h1
    rw [integral_sub (h1.sub' h2) (dot_int' (cube_isLaw n).integrable (cube_off n) u v),
      integral_sub h1 h2, integral_const_mul, cube_dot (cube_isLaw n), mul_zero, sub_zero,
      cube_prod (cube_isLaw n), ← proj_eq (p := tilt t v) (rel_int (factor_cont t v)) (rel_off _)]
  rw [h] at hi
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hi.trans hr) he

lemma slope_bound (he : 0 ≤ E) (hr : square (remainder t v) ≤ E^2)
    {B : ℝ} (hb : 0 ≤ B)
    (hi : ∀ u : V n, dot u u = 1 → |proj u (tilt t v) - proj u f| ≤ B) :
    len (v - (3:ℝ) • mean f) ≤ 3 * (B + E) := by
  apply len_le_of_unit _ (by positivity)
  intro u hu
  have h₁ := abs_le.mp (hi u hu)
  have h₂ := abs_le.mp (rem_project he hr hu)
  rw [dot_sub, dot_smul, abs_le]
  unfold proj at *
  constructor <;> linarith

lemma diff_excess (hf : Integrable f) (hp : Integrable p) :
    (∫ x, |f x - p x|) = mass (excess f p) + mass (excess p f) := by
  unfold mass
  rw [← integral_add (excess_int hf hp) (excess_int hp hf)]
  congr 1
  ext x
  unfold excess
  rcases le_total (f x) (p x) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), add_zero]

lemma loss_eq (hf : IsLaw f) (hp : Integrable p) :
    mass (excess p f) = mass p - 1 + mass (excess f p) := by
  have h : excess p f = (fun x => p x - f x + excess f p x) := by
    ext x
    unfold excess
    rcases le_total (f x) (p x) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), add_zero]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  unfold mass
  rw [h, integral_add (hp.sub' hf.integrable) (excess_int hf.integrable hp),
    integral_sub hp hf.integrable, hf.mass]


def L1 (g : Density n) := ∫ x, |g x|
def residual (p : Density n) (v : V n) : Density n :=
  fun x => p x - cube n x - dot v x * cube n x

lemma L1_add (hf : Integrable f) (hp : Integrable p) :
    L1 (fun x => f x + p x) ≤ L1 f + L1 p := by
  unfold L1
  rw [← integral_add hf.abs hp.abs]
  exact integral_mono (hf.add hp).abs (hf.abs.add hp.abs) (fun x => abs_add_le _ _)

lemma L1_sub (hf : Integrable f) (hp : Integrable p) :
    L1 (fun x => f x - p x) ≤ L1 f + L1 p := by
  unfold L1
  rw [← integral_add hf.abs hp.abs]
  exact integral_mono (hf.sub' hp).abs (hf.abs.add hp.abs) (fun x => abs_sub _ _)

lemma resid_int (hp : Integrable p) (v : V n) : Integrable (residual p v) :=
  (hp.sub (cube_isLaw n).integrable).sub (dot_int (cube_isLaw n).integrable (cube_off n) v)

lemma fit (hf : IsLaw f) (he : 0 ≤ E) (hr : square (remainder t v) ≤ E^2) :
    L1 (residual f v) ≤ 2 * (mass (excess f (tilt t v)) + mass (excess (tilt t v) f) + E) := by
  have hc := cube_isLaw n
  have hp : Integrable (tilt t v) := rel_int (factor_cont t v)
  let g := fun x => f x - (1-t) * cube n x - dot v x * cube n x
  have hg : Integrable g := (hf.integrable.sub (hc.integrable.const_mul _)).sub
    (dot_int hc.integrable (cube_off n) v)
  have hG : L1 g ≤ mass (excess f (tilt t v)) + mass (excess (tilt t v) f) + E := by
    have h := L1_add (hf.integrable.sub' hp) (rel_int (rem_cont t v))
    have heq : g = fun x => f x - tilt t v x + relative (remainder t v) x := by
      ext x
      rw [rem_eq]
      unfold g
      ring
    rw [heq]
    apply h.trans
    unfold L1
    simp_rw [rem_eq, diff_excess hf.integrable hp]
    exact add_le_add_right (rem_abs he hr) _
  have hm : (∫ x, g x) = t := by
    unfold g
    rw [integral_sub (hf.integrable.sub' (hc.integrable.const_mul _))
      (dot_int hc.integrable (cube_off n) v), integral_sub hf.integrable (hc.integrable.const_mul _),
      integral_const_mul, hf.mass, hc.mass, cube_dot hc]
    ring
  have ht : L1 (fun x => t * cube n x) ≤ L1 g := by
    unfold L1
    simp_rw [abs_mul, abs_of_nonneg (hc.nonneg _)]
    rw [integral_const_mul, hc.mass, mul_one, ← hm]
    exact abs_integral_le_integral_abs
  have heq : residual f v = fun x => g x - t * cube n x := by
    ext x
    unfold residual g
    ring
  rw [heq]
  exact (L1_sub hg (hc.integrable.const_mul t)).trans (by linarith)



lemma mean_linear (f : Density n) : linearError f = L1 (residual f ((3:ℝ) • mean f)) := by
  have he (x : V n) : dot ((3:ℝ) • mean f) x = 3 * dot (mean f) x := by
    rw [dot_comm, dot_smul, dot_comm]
  simp only [linearError, L1, residual, he]
  rfl

lemma shift (hf : IsLaw f) (v : V n) :
    linearError f ≤ L1 (residual f v) + len (v - (3:ℝ) • mean f) := by
  let u := v - (3:ℝ) • mean f
  have he : residual f ((3:ℝ) • mean f) =
      fun x => residual f v x + dot u x * cube n x := by
    ext x
    unfold residual u
    rw [dot_comm (v - _), dot_sub, dot_comm x, dot_comm x]
    ring
  rw [mean_linear, he]
  exact (L1_add (resid_int hf.integrable v) (dot_int (cube_isLaw n).integrable
    (cube_off n) u)).trans (add_le_add_right (cube_abs (cube_isLaw n) u) _)

lemma linear_L1 (hf : IsLaw f) :
    |linearError f - 2 * tv f (cube n)| ≤ 3 * meanNorm f := by
  let u := (3:ℝ) • mean f
  have hl : len u = 3 * meanNorm f := by
    rw [← len_mean]
    apply (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (by norm_num) (len_nonneg _))).mp
    unfold u
    rw [len_sq, mul_pow, len_sq, dot_smul, dot_comm, dot_smul]
    ring
  have hc := cube_isLaw n
  have hi := dot_int hc.integrable (cube_off n) u
  have h1 := L1_sub (hf.integrable.sub' hc.integrable) hi
  have h2 := L1_add (resid_int hf.integrable u) hi
  have he : (fun x => residual f u x + dot u x * cube n x) = fun x => f x - cube n x := by
    ext x
    simp [residual]
  rw [he] at h2
  have hh : L1 (fun x => dot u x * cube n x) ≤ 3 * meanNorm f :=
    (cube_abs hc u).trans hl.le
  change L1 (residual f u) ≤ _ at h1
  rw [mean_linear]
  have he' : 2 * tv f (cube n) = L1 (fun x => f x - cube n x) := by unfold tv L1; ring
  rw [he', abs_le]
  change _ ≤ L1 (residual f u) - _ ∧ L1 (residual f u) - _ ≤ _
  constructor <;> linarith


end Linear
end Diagonal
