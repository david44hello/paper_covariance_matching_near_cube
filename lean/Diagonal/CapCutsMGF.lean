-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsBase
public import Diagonal.CapOrderRate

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

/-- Work in coordinates scaled so that k is the threshold for a sum,
and every coefficient has bounded magnitude. -/
def form (u : V n) (x : V n) := Real.sqrt n * (u ⬝ᵥ x)
def gen (u : V n) (z : ℝ) := ∫ x, Real.exp (z * form u x) * cube n x

theorem lap_abs (z : ℝ) : lap |z| = lap z := by
  have he (w : ℝ) : lap w = ∫ t, Real.cosh (w*t)*Linear.box t := by
    simpa only [lap,one_mul] using Linear.box_symm w (g:=fun _ => 1) continuous_const (fun _ => rfl)
  rw [he,he]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  simp only [abs_of_nonpos h,neg_mul,Real.cosh_neg]

theorem gen_eq (u : V n) (z : ℝ) :
    gen u z = ∏ i, lap (z * (Real.sqrt n * u i)) := by
  have h := Linear.box_eq (fun i : Fin n => fun y => Real.exp (z * (Real.sqrt n * u i) * y))
  simpa only [gen,form,dotProduct,Finset.mul_sum,Real.exp_sum,lap,mul_assoc] using h

theorem gen_pos (u : V n) (z : ℝ) : 0 < gen u z := by
  rw [gen_eq]
  exact Finset.prod_pos fun _ _ => zero_lt_one.trans_le (Linear.box_exp _).1

theorem log_gen {u : V n} {z K : ℝ} (hz : 0 ≤ z) (hs : z*K ≤ 1)
    (hu : ∀ i, |u i| * Real.sqrt n ≤ K) :
    |Real.log (gen u z) - z^2*n*(u ⬝ᵥ u)/6| ≤ 3*z*K*(z^2*n*(u ⬝ᵥ u)) := by
  let v (i) := z * (Real.sqrt n * u i)
  have hv : (∑ i, v i ^ 2) = z^2*n*(u ⬝ᵥ u) := by
    simp only [v,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum,dotProduct]
    simp only [sq,mul_assoc]
  rw [← hv,gen_eq,Real.log_prod (fun i _ => (show 0 < lap (z * (Real.sqrt n * u i)) from zero_lt_one.trans_le (Linear.box_exp _).1).ne'),
    Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hvi : |v i| ≤ z*K := by
    unfold v
    rw [abs_mul,abs_mul,abs_of_nonneg hz,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((mul_comm _ _).le.trans (hu i)) hz
  have h := lap_bounds (abs_nonneg _) (hvi.trans hs)
  rw [lap_abs,sq_abs] at h
  change |Real.log (lap (v i)) - v i ^2 / 6| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_left hvi (sq_nonneg (v i))]

theorem gen_rate (ha : Transition.small a) (hm : Transition.moderate a) (hu : Flat u)
    (hnorm : ∀ᶠ n in atTop, u n ⬝ᵥ u n = r) (hc : 0 < c) :
    Rate a (fun n => gen (u n) (tilt a c n)) (c^2*r) := by
  obtain ⟨K,hK,hflat⟩ := hu
  have hz : Tendsto (tilt a c) atTop (𝓝 0) := by
    simpa only [mul_zero,tilt] using! (w_zero ha hm).const_mul (2*c)
  have ht := hz.mul_const K
  rw [zero_mul] at ht
  have he := ht.const_mul (18*c^2*r)
  rw [mul_zero] at he
  refine ⟨Eventually.of_forall fun _ => gen_pos _ _,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [ht.eventually_le_const zero_lt_one,he.eventually_lt_const hε,
    hflat,hnorm,(ell_top ha).eventually (eventually_gt_atTop 0),
    (k_top ha).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n hs hl hf hnorm' hell hk hn
  have h0 : 0 < tilt a c n := mul_pos (by positivity) (div_pos hell hk)
  have ht' := log_gen h0.le hs hf
  have hz' : tilt a c n ^ 2 * n = 6*c^2*ell a n := by
    rw [tilt,mul_pow,w_eq hn hell]; field_simp; ring
  rw [hnorm',hz',abs_le] at ht'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hl
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hell,div_le_iff₀ hell]
  constructor <;> linarith only [ht'.1,ht'.2]

theorem nominal (hb : 0 < b) :
    Transition.small (rate b) ∧ Transition.moderate (rate b) ∧
      Tendsto (fun n => scale n (rate b n)) atTop (𝓝 b) := by
  simpa only [CapScale.rate,ite_eq_left hb] using! CapScale.rate_spec hb.le

theorem own_rate (ha : Transition.small a) : Rate a a (-1) := by
  refine ⟨ha.1.mono fun _ h => h.1,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(ell_top ha).eventually (eventually_gt_atTop 0)] with n he
  unfold ell at *
  rw [one_div,Real.log_inv] at he ⊢
  rw [div_neg,div_self (by linarith : Real.log (a n) ≠ 0)]

end Diagonal.Envelope.Cuts
