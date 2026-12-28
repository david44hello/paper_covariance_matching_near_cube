-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearEvent
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Projected errors and the minimizer's slope on 0 ≤ t ≤ 1. -/

private lemma hell_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r y : ℝ) : 2 * r * |y * (a-b)| ≤ (Real.sqrt a - Real.sqrt b)^2 +
      2 * r^2 * (y^2*a + y^2*b) := by
  have he : |y * (a-b)| =
      |y| * |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    rw [mul_assoc, ← abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity),
      ← abs_mul, ← abs_mul, mul_comm (Real.sqrt a - Real.sqrt b), ← sq_sub_sq,
      Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [he]
  have h := sq_nonneg (|Real.sqrt a - Real.sqrt b| - r * |y| * (Real.sqrt a + Real.sqrt b))
  rw [sub_sq, sq_abs, mul_pow, mul_pow, sq_abs] at h
  have h' : (Real.sqrt a + Real.sqrt b)^2 ≤ 2*(a+b) := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_le_mul_of_nonneg_left h' (mul_nonneg (sq_nonneg r) (sq_nonneg y))]

variable {K R ρ : ℝ} {f : Density n} {u v : V n} {t : ℝ}

lemma weighted_hell [NeZero n] (hi : Hellinger ρ R)
    (hf : IsLaw f) (hc : OnCube f) (hp : Pair f ρ) (hz : 0 < Z f)
    {g : Density n} (hg : Continuous g)
    (h1 : moment (fun x => g x ^ 2) f ≤ K) (h2 : square g ≤ 1) :
    (∫ x, |g x * (f x - cube n x)|) ≤ (R/2 + K + 1) * Real.sqrt (Z f) := by
  let r := Real.sqrt (Z f)
  have hr : 0 < r := Real.sqrt_pos.mpr hz
  have hg' : Continuous (fun x => g x ^ 2) := hg.pow 2
  have hi₁ := continuous_int hg' hf.integrable hc
  have hi₂ := continuous_int hg' (cube_isLaw n).integrable (cube_off n)
  have hi₃ : Integrable (fun x => g x ^ 2 * f x + g x ^ 2 * cube n x) := hi₁.add hi₂
  have hi₄ := continuous_int (p := fun x => f x - cube n x) hg
    (hf.integrable.sub (cube_isLaw n).integrable) (by
      intro x hx; simp [hc x hx, cube_off n x hx])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r)
  rw [← integral_const_mul]
  have hb : Integrable (fun x => (Real.sqrt (f x) - Real.sqrt (cube n x))^2 +
    2 * r^2 * (g x^2 * f x + g x^2 * cube n x)) :=
    (J_int hf).add (hi₃.const_mul _)
  apply (integral_mono (hi₄.abs.const_mul _) hb
    (fun x => hell_point (hf.nonneg x) ((cube_isLaw n).nonneg x) r (g x))).trans
  rw [integral_add (J_int hf) (hi₃.const_mul _), integral_const_mul, integral_add hi₁ hi₂]
  have he := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg r)
  have hh := hi hf hc hp
  unfold J at hh
  unfold square moment at he
  change _ ≤ 2*r*((R/2 + K + 1)*r)
  have he' : r^2 = Z f := Real.sq_sqrt hz.le
  rw [← he'] at hh
  linarith


private lemma w0_point {t a b y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    min a 1 / 24000000 * (if 1/2000 < y then b else 0) ≤
    y * (max (b - Real.exp (-t + -(a*y)) * b) 0 - (1 - Real.exp (-t)) * b) := by
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1/3 ≤ Real.exp (-t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr ht').trans
      Real.exp_one_lt_three.le)
  rcases le_total y 0 with hy|hy
  · rw [ite_eq_right (by linarith : ¬ 1/2000 < y), mul_zero]
    apply mul_nonneg_of_nonpos_of_nonpos hy
    apply sub_nonpos.mpr
    have h := Real.exp_le_exp.mpr (show -t ≤ -t + -(a*y) by nlinarith)
    exact max_le (by linarith [mul_le_mul_of_nonneg_right h hb])
      (mul_nonneg (by linarith) hb)
  · have h := Real.exp_le_exp.mpr (show -t + -(a*y) ≤ -t by nlinarith)
    have h0 : 0 ≤ b - Real.exp (-t + -(a*y)) * b :=
      sub_nonneg.mpr (mul_le_of_le_one_left hb (h.trans h1))
    rw [max_eq_left h0]
    split
    · rename_i hy'
      let r := min a 1
      have hr : 0 ≤ r := le_min ha zero_le_one
      have hr' : r ≤ 1 := min_le_right _ _
      have hr'' : r ≤ a := min_le_left _ _
      have h3 : r / 4000 ≤ 1 - Real.exp (-(a*y)) := by
        have h4 := exp_drop (by positivity : 0 ≤ r/2000) (by linarith)
        have h5 : -(a*y) ≤ -(r/2000) := by nlinarith
        linarith [Real.exp_le_exp.mpr h5]
      have h6 := mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le
      have h7 := mul_le_mul (show 1/2000 ≤ y from hy'.le) h6
        (by positivity) hy
      rw [Real.exp_add]
      change r / 24000000 * b ≤ _
      linarith [mul_le_mul_of_nonneg_right h7 hb]
    · rw [mul_zero]
      apply mul_nonneg hy
      linarith [mul_le_mul_of_nonneg_right h hb]

lemma baseline_proj {u : V n} (hu : dot u u = 1)
    (hv : ∀ x, dot v x = -(len v * dot u x))
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    min (len v) 1 / 24000000000000 ≤ proj u (excess (cube n) (tilt t v)) := by
  let p := tilt t v
  let w := excess (cube n) p
  let g := fun x => dot u x * (w x - (1 - Real.exp (-t)) * cube n x)
  have hc := cube_isLaw n
  have hi := dot_int (excess_int hc.integrable (rel_int (factor_cont t v)))
    (excess_off (cube_off n) (rel_off _)) u
  change Integrable (fun x => dot u x * w x) at hi
  have hj := (dot_int hc.integrable (cube_off n) u).const_mul (1 - Real.exp (-t))
  have he (x : V n) : g x =
      dot u x * w x - (1 - Real.exp (-t)) * (dot u x * cube n x) := by unfold g; ring
  have hg : Integrable g := by
    rw [show g = _ from funext he]
    exact hi.sub hj
  have h := integral_mono ((hc.integrable.indicator (half_meas u)).const_mul
      (min (len v) 1 / 24000000)) hg (by
    intro x
    change _ ≤ dot u x * (max (cube n x - Real.exp (-t + dot v x) * cube n x) 0 -
      (1 - Real.exp (-t)) * cube n x)
    rw [hv]
    exact w0_point ht ht' (len_nonneg v) (hc.nonneg x))
  rw [integral_const_mul, show g = _ from funext he, integral_sub hi hj, integral_const_mul,
    cube_dot hc, mul_zero, sub_zero] at h
  have hmass := mul_le_mul_of_nonneg_left (half_mass u hu)
    (by have := len_nonneg v; positivity : 0 ≤ min (len v) 1 / 24000000)
  change _ ≤ proj u w
  rw [proj_eq (p := w) (excess_int hc.integrable (rel_int (factor_cont t v)))
    (excess_off (cube_off n) (rel_off _))]
  unfold mass at hmass
  linarith



/-- The initial log-concave projection tail estimate of §7. -/
def ProjectionBound (K τ : ℝ) : Prop :=
  ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f → J f ≤ τ →
    ∀ u : V n, dot u u = 1 → moment (fun x => dot u x ^ 2) f ≤ K

lemma centered_slope [NeZero n] (hi : Hellinger ρ R) (hR : 0 < R) (hK : 0 < K)
    {τ : ℝ} (hs : ProjectionBound K τ)
    (hf : IsLaw f) (hc : OnCube f) (hp : Pair f ρ) (hz : 0 < Z f) (hJ : J f ≤ τ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : Centered (excess f (tilt t v))) :
    min (len v) 1 ≤ 24000000000000 * (R/2 + K + 1) * Real.sqrt (Z f) := by
  rcases (len_nonneg v).eq_or_lt with h|h
  · rw [← h, min_eq_left zero_le_one]
    positivity
  obtain ⟨w,hw,hw'⟩ := direction h
  let u := (-1:ℝ) • w
  have hu : dot u u = 1 := by
    unfold u
    rw [dot_smul, dot_comm, dot_smul, hw]; norm_num
  have hv (x : V n) : dot v x = -(len v * dot u x) := by
    unfold u
    rw [dot_comm ((-1:ℝ) • w), dot_smul, dot_comm x, hw']
    ring
  let p := tilt t v
  have hpi : Integrable p := rel_int (factor_cont t v)
  have hpo : OnCube p := rel_off _
  have h1 := baseline_proj hu hv ht ht'
  have h2 : proj u (excess f p) = 0 := by
    change mean (excess f p) = 0 at he
    simp [proj, he, dot]
  have hb := weighted_hell hi hf hc hp hz (dot_cont u) (hs hf hc hJ u hu) (square_dot hu)
  have hh : proj u (excess (cube n) p) - proj u (excess f p) ≤
      ∫ x, |dot u x * (f x - cube n x)| := by
    have hj := (cube_isLaw n).integrable
    have ha := excess_int hj hpi
    have hd := excess_int hf.integrable hpi
    have ho := excess_off (cube_off n) hpo
    have ho' := excess_off hc hpo
    rw [proj_eq ha ho, proj_eq hd ho', ← integral_sub (dot_int ha ho u) (dot_int hd ho' u)]
    apply integral_mono ((dot_int ha ho u).sub' (dot_int hd ho' u))
      (dot_int (hf.integrable.sub' hj) (by intro x hx; simp [hc x hx, cube_off n x hx]) u).abs
    intro x
    dsimp only
    rw [← mul_sub]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold excess
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (f x - cube n x),
      neg_le_abs (f x - cube n x)]
  change _ ≤ proj u (excess (cube n) p) at h1
  linarith


end Linear
end Diagonal
