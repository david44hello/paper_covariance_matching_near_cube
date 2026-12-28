-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderSlice

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

def diff (f : ℝ → ℝ) (x : ℝ) := (f (x+1) - f (x-1)) / 2
def dP (n : ℕ) := diff (P (n-1))
def ddP (n : ℕ) := diff (dP (n-1))
def dddP (n : ℕ) := diff (ddP (n-1))

theorem diff_deriv {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (diff f) (diff g x) x := by
  have h1 := (h (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  have h2 := (h (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  simpa [diff,Function.comp_def] using! (h1.sub h2).div_const 2

theorem window_deriv (_hn : 0 < n) (hc : Continuous (P n)) (x : ℝ) :
    HasDerivAt (P (n+1)) (dP (n+1) x) x := by
  let F (y : ℝ) := ∫ t in (0:ℝ)..y, P n t
  have hF (y : ℝ) : HasDerivAt F (P n y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : P (n+1) = diff F := by
    ext b
    rw [P_window, diff]
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (b-1)) (hc.intervalIntegrable (b-1) (b+1))]
    ring
  rw [he]
  exact diff_deriv hF x


theorem P_cont (hn : 0 < n) : Continuous (P n) := by
  induction n, hn using Nat.le_induction with
  | base => simp_rw [show P 1 = _ from funext P_one]; fun_prop
  | succ n hn ih => exact continuous_iff_continuousAt.mpr fun x => (window_deriv hn ih x).continuousAt

theorem P_deriv (hn : 2 ≤ n) (x : ℝ) : HasDerivAt (P n) (dP n x) x := by
  cases n with
  | zero => omega
  | succ n => exact window_deriv (by omega) (P_cont (by omega)) x

theorem dP_deriv (hn : 3 ≤ n) (x : ℝ) : HasDerivAt (dP n) (ddP n x) x :=
  diff_deriv (P_deriv (by omega : 2 ≤ n-1)) x
theorem ddP_deriv (hn : 4 ≤ n) (x : ℝ) : HasDerivAt (ddP n) (dddP n x) x :=
  diff_deriv (dP_deriv (by omega : 3 ≤ n-1)) x

theorem dP_cont (hn : 2 ≤ n) : Continuous (dP n) := by
  have := P_cont (by omega : 0 < n-1)
  unfold dP diff
  fun_prop

theorem ddP_cont (hn : 3 ≤ n) : Continuous (ddP n) := by
  have := dP_cont (by omega : 2 ≤ n-1)
  unfold ddP diff
  fun_prop

theorem dddP_cont (hn : 4 ≤ n) : Continuous (dddP n) := by
  have := ddP_cont (by omega : 3 ≤ n-1)
  unfold dddP diff
  fun_prop

theorem dP_even (hn : 2 ≤ n) (x : ℝ) : dP n (-x) = dP n x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    simp only [dP, diff, show 2-1 = (1:ℕ) by rfl, P_one]
    rcases le_total x 0 with hx|hx
    · have h1 : max (-x+1) (-1) = -x+1 := max_eq_left (by linarith)
      have h2 : max (x-1) (-1) = -1 := max_eq_right (by linarith)
      rw [h1,h2]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 : max (x+1) (-1) = x+1 := max_eq_left (by linarith)
      have h2 : max (-x-1) (-1) = -1 := max_eq_right (by linarith)
      rw [h1,h2]
      simp only [max_def]
      split_ifs <;> linarith
  | succ n hn ih =>
    have he (b : ℝ) : dP (n+1) b = (∫ y in b-1..b+1, dP n y) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => P_deriv hn y)
        ((dP_cont hn).intervalIntegrable _ _)]
      rfl
    rw [he,he]
    have h := intervalIntegral.integral_comp_neg (a:=x-1) (b:=x+1) (dP n)
    simp only [ih,neg_add_rev,neg_sub] at h
    rw [show -x-1 = -1 + -x by ring, show -x+1 = 1-x by ring]
    exact congrArg (· / 2) h.symm

theorem dP_mono (hn : 2 ≤ n) : MonotoneOn (dP n) (Ici 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx y hy hxy
    have h (z : ℝ) (hz : 0 ≤ z) : dP 2 z = (0 - P 1 (z-1)) / 2 := by
      change (P 1 (z+1) - P 1 (z-1)) / 2 = _
      rw [P_one, max_eq_left (by linarith : (-1:ℝ) ≤ z+1),
        max_eq_right (by linarith : 1 - (z+1) ≤ 0), zero_div]
    rw [h x hx, h y hy]
    linarith [P_anti 1 (show x-1 ≤ y-1 by linarith)]
  | succ n hn ih =>
    have h := dP_deriv (by omega : 3 ≤ n+1)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (dP_cont (by omega)).continuousOn
      (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(h x).deriv]
    change 0 ≤ (dP n (x+1) - dP n (x-1)) / 2
    apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr
    rcases le_total 0 (x-1) with h1|h1
    · exact ih h1 (by simp; linarith) (by linarith)
    rw [← dP_even hn (x-1)]
    exact ih (neg_nonneg.mpr h1) (by simp; linarith) (by linarith)

theorem ddP_nn (hn : 3 ≤ n) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ ddP n x :=
  div_nonneg (sub_nonneg.mpr (dP_mono (n:=n-1) (by omega) (show 0 ≤ x-1 by linarith)
    (show 0 ≤ x+1 by linarith) (by linarith))) (by norm_num)

end Diagonal.Transition.CapOrder
