-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceCross
public import Diagonal.PriceResidual
public import Diagonal.Price

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Tilt
variable {n : ℕ} {f : Density n} {u : V n}

def orientation (a : ℝ) := if 0 ≤ a then (1:ℝ) else -1
def projected (u x : V n) := (2/5)*coord u x
def adjusted (u : V n) (i : Fin n) (x : ℝ) := orientation (u i) * correctedSlope x

theorem adjusted_residual (u : V n) (i) : Residual (adjusted u i) :=
  slope_test.sign _ (by unfold orientation; split <;> norm_num)

theorem adjusted_eq (hu : Signed u) (x : V n) :
    test (adjusted u) x = (∑ i, slope u x i) / Real.sqrt n + projected u x := by
  have he (i : Fin n) : orientation (u i) / Real.sqrt n = u i := by
    unfold orientation
    split
    · next h => exact (hu i).symm.trans (abs_of_nonneg h)
    · next h =>
      have h' := hu i
      rw [abs_of_neg (lt_of_not_ge h)] at h'
      rw [neg_div,← h',neg_neg]
  simp only [test,adjusted,correctedSlope,mul_add,Finset.sum_add_distrib,add_div,
    projected,coord,Finset.sum_div,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show orientation (u i) * (2/5 * x i) / Real.sqrt n =
    2/5 * (orientation (u i) / Real.sqrt n * x i) by ring,he]

theorem projected_sq (hl : 0 < L f) (u : V n) :
    sqAvg f (projected u) / L f = (6*(2/15)^2) * missingSecond f u := by
  rw [sqAvg,missingSecond,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change ((2/5:ℝ)*coord u x)^2 / L f = (6*(2/15)^2) *
    (|coord u x| / Real.sqrt ((2/3) * L f)) ^ 2
  rw [div_pow |coord u x|,sq_abs,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem slope_decomposition (hf : IsLaw f) (hu : Signed u) :
    slopeSquare f u = sqAvg f (test (adjusted u)) + sqAvg f (projected u)
      - 2 * cross f (test (adjusted u)) (projected u) := by
  have hx := cont_test (adjusted_residual u)
  have hy : Continuous (projected u) := continuous_const.mul (cont_coord _)
  have h1 := omitted_test hf (g := fun x => test (adjusted u) x ^ 2) (hx.pow 2)
  have h2 := omitted_test hf (g := fun x => projected u x ^ 2) (hy.pow 2)
  have h3 := omitted_test hf (show Continuous (fun x => test (adjusted u) x * projected u x)
    from hx.mul hy)
  have h12 : Integrable (fun x => test (adjusted u) x ^ 2 + projected u x ^ 2) (omittedLaw f) := h1.add h2
  rw [slopeSquare,sqAvg,sqAvg,cross,← integral_const_mul,← integral_add h1 h2,
    ← integral_sub h12 (h3.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with x
  rw [adjusted_eq hu]
  ring

variable {F : Family} {U : ∀ n, V n}

theorem moments (hF : ∀ᶠ n in atTop, IsLaw (F n) ∧ 0 < eta F n)
    (ha : small (eta F)) (hm : moderate (eta F)) (hs : ∀ᶠ n in atTop, Signed (U n))
    (hc : concentrated F U) :
    Tendsto (fun n => slopeSquare (F n) (U n) / L (F n)) atTop (𝓝 (6 * (2/15)^2)) ∧
    Tendsto (fun n => weightedCross (F n) / L (F n)) atTop (𝓝 0) := by
  constructor
  · have htail : ∀ᶠ n in atTop, subgaussianTail (F n) (U n) := by
      filter_upwards [ha.1,hF,hs] with n hn hn' hs'
      exact signed_tail _ hn'.1 hn.1 hn.2 _ hs'
    have hd := (concentration_iff hF (overshoot hF htail ha.2)).mpr hc
    have h1 := negligible hF ha hm hs hc (fun n => adjusted (U n)) (fun n => adjusted_residual (U n))
    have h2 : Tendsto (fun n => sqAvg (F n) (projected (U n)) / L (F n))
        atTop (𝓝 (6 * (2/15)^2)) := by
      have h := hd.const_mul (6 * (2/15)^2)
      rw [mul_one] at h
      refine h.congr' ?_
      filter_upwards [ha.1] with n hn
      exact (projected_sq (log_pos hn.1 hn.2) _).symm
    have h3 := cross_limit hF ha (X := fun n => test (adjusted (U n)))
      (Y := fun n => projected (U n))
      (fun n => cont_test (adjusted_residual _)) (fun n => continuous_const.mul (cont_coord _)) h1 h2
    have h4 := (h1.add h2).sub (h3.const_mul 2)
    rw [zero_add,mul_zero,sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hF, hs] with n hn hu
    simp only [slope_decomposition hn.1 hu,sub_div,add_div,mul_div_assoc]
    rfl
  · have hr := negligible hF ha hm hs hc (fun _ _ => radial) (fun _ _ => radial_test)
    have hw := negligible hF ha hm hs hc (fun _ _ => centeredWeight) (fun _ _ => weight_test)
    exact cross_limit hF ha (X := fun _ => test (fun _ => radial))
      (Y := fun _ => test (fun _ => centeredWeight))
      (fun n => cont_test (fun _ => radial_test)) (fun n => cont_test (fun _ => weight_test)) hr hw

theorem near_moments {b : ℝ} {A : Basis} (hf : Regime F b) (ha : Near F A)
    (hs : ∀ᶠ n in atTop, Signed (U n)) (hc : concentrated (reframe F A) U) :
    Tendsto (fun n => slopeSquare (reframe F A n) (U n) / L (reframe F A n))
      atTop (𝓝 (6 * (2/15)^2)) ∧
    Tendsto (fun n => weightedCross (reframe F A n) / L (reframe F A n)) atTop (𝓝 0) :=
  moments (near_law hf ha).2 (near_law hf ha).1
    (CapScale.moderate_of_ratio (small_d hf)
      (moderate_of_concentration strict_tail hf ha hs hc) ha) hs hc

end Diagonal.Transition.Tilt
