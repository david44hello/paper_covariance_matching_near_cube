-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceDifferentiate
public import Diagonal.PriceBessel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs
open PriceSums
variable {n : ℕ} {f : Density n} {i j : Fin n}

theorem retained_integral (hf : IsLaw f) (ht : 0 < tv f (cube n)) {H : Density n}
    (hc : Continuous H) :
    (∫ x, H x * retained f x) = (∫ x, H x * cube n x) -
      tv f (cube n) * ∫ x, H x ∂omittedLaw f := by
  rw [omitted_integral hf,← integral_const_mul]
  have h (x : V n) : tv f (cube n) * (H x * omitted f x) =
      H x * cube n x - H x * retained f x := by
    rw [mul_left_comm,omitted,mul_div_cancel₀ _ ht.ne',← mul_sub,retained]
    rcases le_total (f x) (cube n x) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
  simp_rw [h]
  rw [integral_sub (cube_test_int hc) (test_int hf hc),sub_sub_cancel]

theorem occupancy_lower (hf : IsLaw f) (ht : 0 < tv f (cube n))
    (hs : tv f (cube n) < 1/200) (hij : i ≠ j) (u : V n) :
    1/100 ≤ occupancy f i j (signAt u i) (-signAt u j) 0 := by
  let := omitted_prob hf ht
  let W := fun x : V n => weight x i * weight x j
  have hc : Continuous W := (weight_cont i).mul (weight_cont j)
  have he : (∫ x, W x * cube n x) = (2/15)^2 := by
    unfold W weight
    rw [cube_pair i j hij endpointWeight endpointWeight,Tilt.avg_weight,sq]
  have hw : (∫ x, W x ∂omittedLaw f) ≤ 1 := by
    refine (integral_mono (omitted_test hf hc) (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
    intro x
    exact (mul_le_of_le_one_left (w_nn _) (w_le _)).trans (w_le _)
  simp only [occupancy,integrand,mul_zero,add_zero]
  change 1/100 ≤ ∫ x, W x * retained f x
  rw [retained_integral hf ht hc,he]
  linarith only [hs,mul_le_of_le_one_right ht.le hw]

theorem entry_retained (hf : IsLaw f) (ht : 0 < tv f (cube n)) (hij : i ≠ j) (u : V n) :
    (∫ x, slope u x i * weight x j * retained f x) = -tv f (cube n) * entry f u i j := by
  have h : (∫ x, slope u x i * weight x j * cube n x) = 0 := by
    unfold slope weight
    rw [cube_pair i j hij (fun t => (if 0 ≤ u i then (1:ℝ) else -1) * endpointSlope t)
      endpointWeight,slope_avg,zero_mul]
  rw [retained_integral hf ht (show Continuous (fun x => slope u x i * weight x j) from
    (slope_cont _ _).mul (weight_cont _)),h,zero_sub,neg_mul,entry]

theorem first_eq (hf : IsLaw f) (ht : 0 < tv f (cube n)) (hij : i ≠ j) (u : V n) :
    first f i j (signAt u i) (-signAt u j) 0 =
      -tv f (cube n) * (entry f u i j - entry f u j i) := by
  have h (x : V n) :
      firstTerm (x i) (x j) (signAt u i) (-signAt u j) 0 * retained f x =
        slope u x i * weight x j * retained f x - slope u x j * weight x i * retained f x := by
    simp only [firstTerm,signAt,slope,weight,mul_zero,add_zero]
    ring
  have hi (k l : Fin n) : Integrable (fun x => slope u x k * weight x l * retained f x) :=
    test_int hf (g := fun x => slope u x k * weight x l) ((slope_cont _ _).mul (weight_cont _))
  simp only [first,h]
  rw [integral_sub (hi _ _) (hi _ _),entry_retained hf ht hij,entry_retained hf ht hij.symm,mul_sub]

theorem radial_weight (hij : i ≠ j) :
    (∫ x : V n, curvature x i * weight x j * cube n x) = 0 := by
  change (∫ x : V n, Tilt.radial (x i) * endpointWeight (x j) * cube n x) = _
  rw [cube_pair i j hij Tilt.radial endpointWeight,Tilt.radial_test.centered,zero_mul]

theorem second_cube (hij : i ≠ j) (u : V n) :
    (∫ x, secondTerm u x i j * cube n x) = 0 := by
  let C := fun (i j : Fin n) (x : V n) => curvature x i * weight x j * cube n x
  let S := fun x => slope u x i * slope u x j * cube n x
  have hi (i j) : Integrable (C i j) :=
    cube_test_int (h := fun x => curvature x i * weight x j)
      (by unfold curvature weight endpointWeight; fun_prop)
  have hj : Integrable S := cube_test_int (h := fun x => slope u x i * slope u x j)
    ((slope_cont _ _).mul (slope_cont _ _))
  have hk : Integrable (fun x => C i j x + C j i x) := (hi i j).add (hi j i)
  have he (x) : secondTerm u x i j * cube n x = C i j x + C j i x - 2 * S x := by
    unfold secondTerm pairTerm C S
    ring
  simp_rw [he]
  rw [integral_sub hk (hj.const_mul _),integral_const_mul,integral_add (hi i j) (hi j i)]
  unfold C S
  rw [radial_weight hij,radial_weight hij.symm,slope_orthogonal u i j hij]
  norm_num

end Diagonal.Transition.Pairs
