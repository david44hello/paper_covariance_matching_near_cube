-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftGeometry
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

theorem scalar_gap {x : ℝ} (hx : 0 ≤ x) (hk : 0 < k) :
    Real.exp (-x) - max 0 (1 - x / k) ^ k ≤ 4/k := by
  have h0 : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : 1 - x^2/k ≤ max 0 (1 - x / k) ^ k * Real.exp x := by
    rcases le_total x (k : ℝ) with h | h
    · have he : 0 ≤ 1-x/k := sub_nonneg.mpr ((div_le_one h0).mpr h)
      have h2 : (1+x/k)^k ≤ Real.exp x := by
        refine (pow_le_pow_left₀ (by positivity) (show 1+x/k ≤ Real.exp (x/k) by
          linarith [Real.add_one_le_exp (x/k)]) k).trans_eq ?_
        rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ h0.ne']
      rw [max_eq_right he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (pow_nonneg he _))
      rw [← mul_pow,show (1-x/k)*(1+x/k) = 1+(-(x/k)^2) by ring]
      have hh : -2 ≤ - (x/k)^2 := by
        nlinarith [div_nonneg hx h0.le, (div_le_one h0).mpr h]
      refine le_trans ?_ (one_add_mul_le_pow hh k)
      exact le_of_eq (by field_simp; ring)
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (sub_nonpos.mpr ((le_div_iff₀ h0).mpr (by nlinarith)))
      (by positivity)
  have h3 : x^2 ≤ 4 * Real.exp x := by
    have ht := pow_le_pow_left₀ (show 0 ≤ x/2 by positivity)
      (show x/2 ≤ Real.exp (x/2) by linarith [Real.add_one_le_exp (x/2)]) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at ht
    linarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos x)
  rw [sub_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith only [h1,show x^2/k ≤ 4/k*Real.exp x by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h3 h0.le]

variable (P : Potential f) (i : Fin (n+1))

theorem density_gap (hk : 0 < k) (t : ℝ) (x : V n) :
    P.M * sectionAt f i t x - density P i k t x ≤ 4/k := by
  rcases (P.law.nonneg (i.insertNth t x)).eq_or_lt with h | h
  · rw [sectionAt,← h,mul_zero]
    exact (sub_nonpos.mpr (density_nn _ _ _ _ _)).trans (by positivity)
  rw [sectionAt,← P.rep _ h]
  simpa only [density,rad,Match.Potential.height,h,↓reduceIte] using
    scalar_gap (P.wpos _ h) hk

end Diagonal.Paths.Lifting
