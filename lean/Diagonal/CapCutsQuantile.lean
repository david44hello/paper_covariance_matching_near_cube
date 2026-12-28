-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsLevel

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open Diagonal.Transition.CapOrder (lap lap_bounds w k ell w_eq w_zero ell_top k_top
  Rate tilt scaled tilt_exp)
variable {a : ℕ → ℝ} {u v : ∀ n, V n} {c r : ℝ}

variable (X : Cuts b M B)

/-- The scalar quantile in the manuscript is only specified asymptotically
for strictly positive eigenvalues. -/
theorem loc_limit (hb : 0 < b) {j : Fin M.k} (hj : 0 < X.l j) :
    Tendsto (fun n => X.loc n j / k (rate b) n) atTop (𝓝 1) := by
  have hk := (k_top (nominal hb).1).eventually (eventually_gt_atTop 0)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro d hd
    obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hd zero_lt_one)
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hc
    filter_upwards [X.loc_lower hb j h2 hc',hk] with n hn h
    exact h1.trans ((lt_div_iff₀ h).mpr hn)
  intro d hd
  filter_upwards [X.loc_upper hb hj hd,hk] with n hn h
  exact (div_lt_iff₀ h).mpr hn

theorem threshold_sq_ratio (hb : 0 < b) {j : Fin M.k} (hj : 0 < X.l j) :
    Transition.ratio (fun n => (X.s n j)^2) (fun n => 2/3 * Real.log (1 / rate b n)) := by
  have h := (X.loc_limit hb hj).pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (ell_top (nominal hb).1).eventually (eventually_gt_atTop 0)] with n hn he
  rw [loc,div_pow,mul_pow,Real.sq_sqrt (by positivity),k,Real.sq_sqrt (by positivity)]
  unfold ell
  field_simp

end Diagonal.Envelope.Cuts
