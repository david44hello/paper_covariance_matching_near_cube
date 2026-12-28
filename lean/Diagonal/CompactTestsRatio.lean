-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityMatrix
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {A d t : ℝ} {w : ℝ → ℝ}

theorem marginal_lower (E : Expansion w A d) (h : |t| ≤ 3/4) (hd : A*d ≤ 1/8) :
    0 < w t ∧ Real.exp (E.h + E.slope*t) * (1-4*A*d) ≤ 2*w t := by
  have ht : |t| < 1 := by linarith
  have hu := E.bounds _ ht
  have hb : E.u t ≤ 4*A*d := by nlinarith [hu.1,hu.2.2]
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) (Real.exp_pos (E.h + E.slope*t)).le
  have h1 := E.formula _ ht
  have h2 : 0 < 1-4*A*d := by linarith
  have h3 := mul_pos (Real.exp_pos (E.h + E.slope*t)) h2
  constructor <;> linarith only [hh,h1,h3]

theorem marginal_ratio (E : Expansion w A d) (h : |t| ≤ 3/4) (hd : A*d ≤ 1/8) :
    w 0 / Real.sqrt (w t * w (-t)) ≤ 1 + 8*A*d := by
  obtain ⟨hp,hp'⟩ := marginal_lower E h hd
  obtain ⟨hn,hn'⟩ := marginal_lower E (t := -t) (by rwa [abs_neg]) hd
  have h0 : 2*w 0 ≤ Real.exp E.h := by
    rw [E.formula _ (by norm_num),mul_zero,add_zero]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (E.bounds 0 (by norm_num)).1)
  have h1 : 0 < 1-4*A*d := by linarith
  have h2 := mul_le_mul hp' hn' (mul_pos (Real.exp_pos _) h1).le (by positivity)
  rw [mul_mul_mul_comm,← Real.exp_add,show E.h+E.slope*t+(E.h+E.slope*(-t)) = E.h+E.h by ring,
    Real.exp_add] at h2
  have he : Real.exp E.h * (1-4*A*d) ≤ 2 * Real.sqrt (w t * w (-t)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow 2,Real.sq_sqrt (by positivity)]
    linarith only [h2]
  have h3 := (abs_nonneg _).trans E.height
  have h4 : 1 ≤ (1-4*A*d)*(1+8*A*d) := by nlinarith [mul_nonneg h3 (sub_nonneg.mpr hd)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h0, mul_le_mul_of_nonneg_left h4 (Real.exp_pos E.h).le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ 1+8*A*d by linarith)]

end Diagonal.CompactTests

