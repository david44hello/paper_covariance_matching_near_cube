-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearProduct
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Uniform L² Taylor bounds. We use the same integrable majorant for
the first and second remainders. -/

private lemma exp_remainders (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| ∧
    |Real.exp x - 1 - x| ≤ |x| * |Real.exp x - 1| := by
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    linarith
  have h2 := Real.add_one_le_exp x
  constructor
  · rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1)]
      exact h1
    · rw [abs_of_nonpos h, abs_of_nonpos (by
        linarith [Real.exp_le_one_iff.mpr h] : Real.exp x - 1 ≤ 0)]
      exact (show -(Real.exp x - 1) ≤ -x by linarith).trans
        (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith)))
  · rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1 - x), ← abs_mul]
    exact (show Real.exp x - 1 - x ≤ x * (Real.exp x - 1) by linarith).trans (le_abs_self _)

private lemma scalar_both {u z : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (Real.exp (u*z) - 1)^2 ≤ u^2 * (Real.exp (6*z) + Real.exp (-6*z)) ∧
    (Real.exp (u*z) - 1 - u*z)^2 ≤ (u^2)^2 * (Real.exp (6*z) + Real.exp (-6*z)) := by
  obtain ⟨h1, h2⟩ := exp_remainders (u*z)
  have hz : |u*z| ≤ |z| := by rw [abs_mul, abs_of_nonneg hu]; exact mul_le_of_le_one_left (abs_nonneg _) hu'
  have hz' : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
  have hh : |u*z| ≤ u * Real.exp |z| := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hz' hu
  have ha := h1.trans (mul_le_mul hh (Real.exp_le_exp.mpr hz)
    (Real.exp_pos _).le (by positivity))
  have hb := h2.trans (mul_le_mul hh ha (abs_nonneg _) (by positivity))
  have he : Real.exp (6*|z|) ≤ Real.exp (6*z) + Real.exp (-6*z) := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, show 6 * -z = -6*z by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hi : Real.exp |z| ^ 6 ≤ Real.exp (6*z) + Real.exp (-6*z) := by
    rw [← Real.exp_natCast_mul]
    norm_num
    simpa only [neg_mul] using he
  constructor
  · apply (sq_le_sq.mpr (ha.trans (le_abs_self _))).trans
    have h4 : Real.exp |z| ^ 4 ≤ Real.exp |z| ^ 6 :=
      pow_le_pow_right₀ (Real.one_le_exp (abs_nonneg _)) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left (h4.trans hi) (sq_nonneg u)]
  · apply (sq_le_sq.mpr (hb.trans (le_abs_self _))).trans
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (u^2))]


private lemma scaled_mgf (t : ℝ) (v : V n) (u a : ℝ) (hu : 0 ≤ u)
    (he : u^2 = t^2 + dot v v) (ha : |a| ≤ 6) :
    (∫ x, Real.exp (a * ((-t + dot v x)/u)) * cube n x) ≤ Real.exp 24 := by
  let c := a / u
  have h1 : |c * t| ≤ 6 := by
    by_cases hz : u = 0
    · simp [c, hz]
    unfold c
    rw [abs_mul, abs_div, abs_of_nonneg hu,
      div_mul_eq_mul_div, div_le_iff₀ (lt_of_le_of_ne hu (Ne.symm hz))]
    have ht : |t| ≤ u := le_of_sq_le_sq
      (by rw [sq_abs, he, ← len_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) hu
    exact mul_le_mul ha ht (abs_nonneg _) (by norm_num)
  have h2 : c^2 * dot v v ≤ 36 := by
    by_cases hz : u = 0
    · simp [c, hz]
    unfold c
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_ne_zero hz)]
    have ha' : a^2 ≤ 36 := by nlinarith [sq_abs a, abs_nonneg a]
    exact mul_le_mul ha' (by nlinarith : dot v v ≤ u^2)
      (by rw [← len_sq]; positivity) (by norm_num)
  have hh (x : V n) : a * ((-t + dot v x)/u) = -(c*t) + dot (c • v) x := by
    rw [dot_comm (c • v), dot_smul, dot_comm]
    unfold c
    ring
  simp_rw [hh, Real.exp_add, mul_assoc, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mgf_bounds (c • v)).2 (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp, dot_smul, dot_comm, dot_smul]
  linarith [abs_le.mp h1]

lemma normalized_arg (t : ℝ) (v x : V n) (u : ℝ) (he : u^2 = t^2 + dot v v) :
    u * ((-t + dot v x)/u) = -t + dot v x := by
  by_cases hz : u = 0
  · have h0 : t = 0 := by rw [← len_sq] at he; nlinarith [sq_nonneg (len v)]
    have hv : v = 0 := by
      ext i
      have hi := Finset.single_le_sum (f := fun j => v j * v j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change _ ≤ dot v v at hi
      change v i = 0
      nlinarith
    simp [hz, h0, hv, dot]
  exact mul_div_cancel₀ _ hz



private lemma integrate_scaled (t : ℝ) (v : V n) (u : ℝ) (hu : 0 ≤ u)
    (he : u^2 = t^2 + dot v v) {F : Density n} (hf : Continuous F)
    {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ x, F x ^ 2 ≤ a * (Real.exp (6 * ((-t + dot v x)/u)) +
        Real.exp (-6 * ((-t + dot v x)/u)))) :
    square F ≤ a * (2 * Real.exp 24) := by
  let g (c : ℝ) := fun x => Real.exp (c * ((-t + dot v x)/u))
  have hi (c : ℝ) : Integrable (fun x => g c x * cube n x) :=
    rel_int (F := g c) (by unfold g dot; fun_prop)
  have hj : Integrable (fun x => a * (g 6 x * cube n x + g (-6) x * cube n x)) :=
    ((hi 6).add (hi (-6))).const_mul a
  apply (integral_mono (sq_int F (rel_int (hf.pow 2))) hj ?_).trans
  · rw [integral_const_mul, integral_add (hi _) (hi _)]
    apply mul_le_mul_of_nonneg_left _ ha
    rw [two_mul]
    exact add_le_add (scaled_mgf t v u 6 hu he (by norm_num))
      (scaled_mgf t v u (-6) hu he (by norm_num))
  · intro x
    change _ ≤ a * (g 6 x * cube n x + g (-6) x * cube n x)
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb x) ((cube_isLaw n).nonneg x)

def productC : ℝ := 18 * Real.exp 24

lemma product_pos : 0 < productC := by unfold productC; positivity

theorem product_estimate : ProductEstimate productC := by
  constructor
  intro n t v hsmall
  let q := t^2 + dot v v
  let u := Real.sqrt q
  have hq : 0 ≤ q := by unfold q; rw [← len_sq]; positivity
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have he : u^2 = t^2 + dot v v := Real.sq_sqrt hq
  have hu' : u ≤ 1 := by nlinarith
  have hs (x : V n) := scalar_both (z := (-t + dot v x)/u) hu hu'
  simp_rw [normalized_arg t v _ u he, he] at hs
  have h1 := integrate_scaled t v u hu he (F := fun x => factor t v x - 1)
    ((factor_cont t v).sub continuous_const) hq (fun x => (hs x).1)
  have h2 := integrate_scaled t v u hu he (rem_cont t v) (sq_nonneg q)
    (fun x => by
      rw [remainder, factor, show Real.exp (-t + dot v x) - (1-t) - dot v x =
          Real.exp (-t + dot v x) - 1 - (-t + dot v x) by ring]
      exact (hs x).2)
  change deviation (factor t v) ≤ q * (2 * Real.exp 24) at h1
  change deviation (factor t v) ≤ productC * q ∧ cost (tilt t v) ≤ productC * q ∧
    square (remainder t v) ≤ (productC * q)^2
  unfold productC
  refine ⟨by linarith [mul_nonneg hq (Real.exp_pos 24).le], ?_, ?_⟩
  · linarith [tilt_cost_le hsmall]
  · have hh : 2 * Real.exp 24 ≤ (18 * Real.exp 24)^2 := by
      nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 24)]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg q)]


end Linear
end Diagonal
