-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BlockLimitLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open ProbabilityTheory Matrix
namespace Diagonal.Envelope
open scoped Matrix.Norms.Frobenius

namespace BlockLimit
open Transition.Crossing
variable {n k : ℕ} {b : ℝ}

/-! Remove the Gaussian factor from each characteristic function. The remaining
factor differs from one by fourth order at the origin. Its product is therefore
stable under changes small in the sup norm on arrays of bounded energy. -/

def correction (x : ℝ) := Real.sinc (x * Real.sqrt 3) * Real.exp (x ^ 2 / 2)

theorem correction_bound {x a : ℝ} (h : x ^ 2 ≤ a) :
    |correction x| ≤ Real.exp (a / 2) := by
  rw [correction, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sinc_le_one _)).trans
    (Real.exp_le_exp.mpr (by linarith))

theorem correction_small {x a ε : ℝ} (h : x ^ 2 ≤ a) (ha : a ≤ min (1/3) (ε/9)) :
    |correction x - 1| ≤ Real.exp (a/2) * (ε * x ^ 2) := by
  have hx : (x * Real.sqrt 3) ^ 2 = x ^ 2 * 3 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs := sinc_error (t := x * Real.sqrt 3) (by
    nlinarith [sq_abs (x * Real.sqrt 3), (le_min_iff.mp ha).1])
  rw [hx, show -(x^2 * 3) / 6 = -(x^2 / 2) by ring] at hs
  have he : correction x - 1 =
      Real.exp (x ^ 2 / 2) * (Real.sinc (x * Real.sqrt 3) - Real.exp (-(x ^ 2 / 2))) := by
    rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, correction, mul_comm]
  rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hs.trans ?_) (abs_nonneg _)
    (Real.exp_pos _).le
  have hε : x^2 * 9 ≤ ε := by linarith [(le_min_iff.mp ha).2]
  nlinarith only [mul_le_mul_of_nonneg_right hε (sq_nonneg x)]

theorem correction_uniform {K ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, x^2 + y^2 ≤ K → |x - y| < δ →
      |correction x - correction y| ≤
        Real.exp ((x^2 + y^2)/2) * (ε * (x^2 + y^2)) := by
  let r := min (1/3) (ε/9)
  have hr : 0 < r := by unfold r; positivity
  have hc : Continuous correction := by unfold correction; fun_prop
  have hu := (isCompact_Icc (a := -Real.sqrt K) (b := Real.sqrt K)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε*r) (by positivity)
  refine ⟨δ,hδ, fun x y hxy h => ?_⟩
  have hx : x^2 ≤ x^2 + y^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hy : y^2 ≤ x^2 + y^2 := le_add_of_nonneg_left (sq_nonneg _)
  rcases le_total (x^2 + y^2) r with hl|hl
  · refine (abs_sub_le _ 1 _).trans ?_
    rw [abs_sub_comm 1, mul_add ε, mul_add (Real.exp _)]
    exact add_le_add (correction_small hx hl) (correction_small hy hl)
  have hi (z : ℝ) (hz : z^2 ≤ K) : z ∈ Icc (-Real.sqrt K) (Real.sqrt K) :=
    ⟨Real.neg_sqrt_le_of_sq_le hz, Real.le_sqrt_of_sq_le hz⟩
  rw [← Real.dist_eq] at h ⊢
  refine (hd x (hi _ (hx.trans hxy)) y (hi _ (hy.trans hxy)) h).le.trans ?_
  exact (mul_le_mul_of_nonneg_left hl hε.le).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))

def factor (v : V n) := ∏ j, correction (v j)

theorem factor_close {K ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} (v w : V m), energy v + energy w ≤ K →
      (∀ j, |v j - w j| < δ) →
      |factor v - factor w| ≤ Real.exp (K/2) * (ε * K) := by
  obtain ⟨δ,hδ,hd⟩ := correction_uniform (K := K) hε
  refine ⟨δ,hδ,fun {m} v w hK h => ?_⟩
  let e (j : Fin m) := v j^2 + w j^2
  have he (j) : 0 ≤ e j := by unfold e; positivity
  have hs : ∑ j, e j ≤ K := by simpa only [e, Finset.sum_add_distrib, energy] using hK
  have hmax (j) : e j ≤ K := (Finset.single_le_sum (fun i _ => he i)
    (Finset.mem_univ j)).trans hs
  have hp := prod_diff Finset.univ (fun j => correction (v j)) (fun j => correction (w j))
    (fun j => Real.exp (e j / 2)) (fun j => ε * e j) (fun j => mul_nonneg hε.le (he j))
    (fun j => correction_bound (le_add_of_nonneg_right (sq_nonneg _)))
    (fun j => correction_bound (le_add_of_nonneg_left (sq_nonneg _)))
    (fun j => hd _ _ (hmax j) (h j))
  rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum] at hp
  exact hp.trans (mul_le_mul (Real.exp_le_exp.mpr (by linarith))
    (mul_le_mul_of_nonneg_left hs hε.le)
    (mul_nonneg hε.le (Finset.sum_nonneg fun j _ => he _)) (Real.exp_pos _).le)

theorem factor_stable {N : Dims} (v w : ∀ i, V (N i)) {K : ℝ} (hK : 0 < K)
    (hvw : ∀ᶠ i in atTop, energy (v i) + energy (w i) ≤ K)
    (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, |v i j - w i j| < δ) :
    Tendsto (fun i => factor (v i) - factor (w i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := (ε/2) / (Real.exp (K/2)*K)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,h⟩ := factor_close (K := K) hη
  filter_upwards [hvw,hd δ hδ] with i hi hi'
  rw [Real.dist_eq, sub_zero]
  refine (h _ _ hi hi').trans_lt ?_
  rw [show Real.exp (K/2) * (η*K) = ε/2 by unfold η; field_simp]
  exact half_lt_self hε

theorem factor_eq (v : V n) :
    factor v * Real.exp (-(energy v) / 2) = ∏ j, Real.sinc (v j * Real.sqrt 3) := by
  rw [factor]
  simp only [correction, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
    energy, mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]

theorem φ_factor (M : Rect k n) (t : V k) :
    φ (law M) t = ↑(factor (t ᵥ* M) * Real.exp (-(energy (t ᵥ* M)) / 2)) := by
  rw [φ_law, char_proj, factor_eq]

end BlockLimit
end Diagonal.Envelope

