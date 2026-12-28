-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsRate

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

open Diagonal.Transition.CapOrder (sideMass proj_lc LC cube_neg)

theorem prob_anti (u : V n) : Antitone (prob u) := by
  intro x y h
  exact setIntegral_mono_set (cube_isLaw n).integrable.integrableOn
    (Eventually.of_forall (cube_isLaw n).nonneg)
    (Eventually.of_forall (show plus u y ⊆ plus u x from fun _ hv => lt_of_le_of_lt h hv))

theorem prob_lc (u : V n) : LC (prob u) := by
  have he : prob u = sideMass (Real.sqrt n • u) := by
    ext x
    rw [prob_def,← integral_indicator (plus_meas u x)]
    have h : plus u x = Diagonal.Linear.half (Real.sqrt n • u) x := by
      ext y
      change x < Real.sqrt n * (u ⬝ᵥ y) ↔ x < (Real.sqrt n • u) ⬝ᵥ y
      rw [smul_dotProduct,smul_eq_mul]
    rw [h]
    rfl
  rw [he]
  exact proj_lc _

theorem tail_prob (hn : 0 < n) (u : V n) {s : ℝ} (hs : 0 ≤ s) :
    tail u s = 2*prob u (Real.sqrt n*s) := by
  let E := {x | s < |u ⬝ᵥ x|}
  let D := plus u (Real.sqrt n*s)
  let f := D.indicator (cube n)
  have he : MeasurableSet E := measurableSet_lt measurable_const (dot_cont _).abs.measurable
  have hd : MeasurableSet D := plus_meas _ _
  have hi : Integrable f := (cube_isLaw n).integrable.indicator hd
  have hh : Integrable (fun x => f (-x)) := hi.comp_neg
  rw [tail,prob_def,← integral_indicator he,← integral_indicator hd,two_mul]
  change _ = (∫ x, f x) + ∫ x, f x
  conv_rhs => rhs; rw [← integral_neg_eq_self f volume]
  rw [← integral_add hi hh]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hv (y) : y ∈ D ↔ s < u ⬝ᵥ y :=
    mul_lt_mul_iff_right₀ (by positivity : 0 < Real.sqrt n)
  have hw : -x ∈ D ↔ s < -(u ⬝ᵥ x) := by rw [hv,dotProduct_neg]
  change E.indicator (cube n) x = D.indicator (cube n) x + D.indicator (cube n) (-x)
  by_cases h : x ∈ D
  · have h1 := hv x |>.mp h
    have h2 : x ∈ E := h1.trans_le (le_abs_self _)
    rw [indicator_of_mem h2,indicator_of_mem h,indicator_of_notMem (mt hw.mp (by linarith)),add_zero]
  rw [indicator_of_notMem h,zero_add]
  by_cases h' : -x ∈ D
  · have h1 := hw.mp h'
    have h2 : x ∈ E := h1.trans_le (neg_le_abs _)
    rw [indicator_of_mem h2,indicator_of_mem h',cube_neg]
  have h2 : x ∉ E := by
    change ¬s < |u ⬝ᵥ x|
    exact not_lt.mpr (abs_le.mpr ⟨by linarith [le_of_not_gt (mt hw.mpr h')],
      le_of_not_gt (mt (hv x).mpr h)⟩)
  rw [indicator_of_notMem h2,indicator_of_notMem h']

variable (X : Cuts b M B)

/-- The cut location in the units of form. -/
def loc (n : ℕ) (j : Fin M.k) := Real.sqrt n * X.s n j

theorem loc_mass : ∀ᶠ n in atTop, ∀ j,
    2 * prob (X.u n j) (X.loc n j) = X.l j * rate b n := by
  filter_upwards [X.levels,eventually_gt_atTop 0] with n ht hn j
  exact (tail_prob hn (X.u n j) (ht j).1.le).symm.trans (ht j).2

theorem normal_rate (hb : 0 < b) (j : Fin M.k) (hc : 0 < c) :
    Rate (rate b) (fun n => prob (X.u n j) (c*k (rate b) n)) (-(c^2)) :=
  large_rate (nominal hb).1 (nominal hb).2.1 (X.flat j)
    (X.units.mono fun _ hn => hn j) hc (scaled (nominal hb).1 c)

theorem loc_lower (hb : 0 < b) (j : Fin M.k) (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ n in atTop, c*k (rate b) n < X.loc n j := by
  have ha := (nominal hb).1
  have hl : X.l j ≤ 1 := (Finset.single_le_sum (f:=X.l) (fun i _ => X.nonneg i)
    (Finset.mem_univ j)).trans_eq X.total
  filter_upwards [X.loc_mass,rate_pos hb,
    Rate.lt ha (own_rate ha) (X.normal_rate hb j hc) (by nlinarith)] with n hm hp he
  by_contra! h
  linarith only [he,hm j,prob_anti (X.u n j) h,mul_le_of_le_one_left hp.le hl,hp]

theorem loc_upper (hb : 0 < b) {j : Fin M.k} (hj : 0 < X.l j) (hc : 1 < c) :
    ∀ᶠ n in atTop, X.loc n j < c*k (rate b) n := by
  have ha := (nominal hb).1
  have hr := Rate.shift ha (own_rate ha) (show 0 < X.l j/2 by positivity)
  filter_upwards [X.loc_mass,Rate.lt ha (X.normal_rate hb j (zero_lt_one.trans hc)) hr
    (by nlinarith)] with n hm he
  by_contra! h
  linarith only [he,hm j,prob_anti (X.u n j) h]

end Diagonal.Envelope.Cuts
