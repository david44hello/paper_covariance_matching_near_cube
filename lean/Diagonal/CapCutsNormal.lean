-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsProjection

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

theorem k_factor (hn : 0 < n) (ha : 0 < ell a n) (c : ℝ) :
    Real.sqrt n * (3*(c*k a n)^2/n) * a n = 2*c^2*scale n (a n) := by
  rw [mul_pow,k,Real.sq_sqrt (by positivity),scale]
  unfold ell
  field_simp

theorem tilt_large (ha : Transition.small a) (hc : 0 < c) :
    ∀ᶠ n in atTop, 2 ≤ tilt a c n * (c*k a n) := by
  filter_upwards [(ell_top ha).eventually (eventually_ge_atTop (1/c^2)),
    (k_top ha).eventually (eventually_gt_atTop 0)] with n he hk
  rw [div_le_iff₀ (by positivity : 0 < c^2)] at he
  rw [show tilt a c n * (c*k a n) = 2*c^2*ell a n by unfold tilt w; field_simp]
  linarith

variable (X : Cuts b M B)

theorem second_lower (hb : 0 < b) (j : Fin M.k) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ n in atTop, 2*c^2*scale n (rate b n)*X.l j ≤ squareMass (X.u n j) (X.cap n j) := by
  have ha := (nominal hb).1
  filter_upwards [X.loc_lower hb j hc hc',X.mass,
    (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hloc hm he hk hn
  have hcut (x) (hx : x ∈ X.cap n j) : c*k (rate b) n ≤ |form (X.u n j) x| := by
    rw [form,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hloc.le.trans (mul_le_mul_of_nonneg_left (le_of_lt hx) (Real.sqrt_nonneg _))
  have h := sq_lower hn (X.cap_meas n j) (mul_pos hc hk) hcut
  rw [hm j,mul_comm (X.l j),← mul_assoc, k_factor hn he] at h
  exact h

theorem second_upper (hb : 0 < b) (j : Fin M.k) (hc : 1 < c) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (2*c^2*b*X.l j)) ∧
      ∀ᶠ n in atTop, squareMass (X.u n j) (X.cap n j) ≤ U n := by
  obtain ⟨ha,hm,hs⟩ := nominal hb
  have hu := X.flat j
  have hn := X.units.mono fun _ h => h j
  have hh : c^2*1 - 2*c*c < -1 := by nlinarith
  have hc' := zero_lt_one.trans hc
  have h1 := bound_small ha hm hu hn hc' hh
  have h2 := bound_small ha hm hu.neg (by
    filter_upwards [hn] with n h
    simpa only [neg_dotProduct,dotProduct_neg,neg_neg] using h) hc' hh
  have h := (hs.const_mul (2*c^2)).mul ((h1.const_add (X.l j)).add h2)
  rw [add_zero,add_zero] at h
  refine ⟨_,h,?_⟩
  filter_upwards [tilt_large ha hc',X.mass,rate_pos hb,(ell_top ha).eventually (eventually_gt_atTop 0),
    (k_top ha).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n ht hh hp he hk hn
  refine (sq_upper (S:=X.cap n j) (v:=X.u n j) hn (mul_pos hc' hk) ht).trans_eq ?_
  rw [hh j,← k_factor hn he]
  field_simp

theorem second_limit (hb : 0 < b) (j : Fin M.k) :
    Tendsto (fun n => squareMass (X.u n j) (X.cap n j)) atTop (𝓝 (2*b*X.l j)) := by
  let F (c : ℝ) := 2*c^2*b*X.l j
  have hc : Continuous F := by unfold F; fun_prop
  have he : F 1 = 2*b*X.l j := by simp [F]
  rw [← he]
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    have ht : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := hc.continuousWithinAt
    have hδ : ∀ᶠ c in 𝓝[<] (1:ℝ), c < 1 := self_mem_nhdsWithin
    have hpos : ∀ᶠ c in 𝓝[<] (1:ℝ), 0 < c :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨c,hc1,hc0,hc⟩ := (hδ.and (hpos.and (ht.eventually_const_lt hy))).exists
    have hv := (((nominal hb).2.2.const_mul (2*c^2)).mul_const (X.l j)).eventually_const_lt hc
    filter_upwards [hv,X.second_lower hb j hc0 hc1] with n h1 h2
    exact lt_of_lt_of_le h1 h2
  · intro y hy
    have ht : Tendsto F (𝓝[>] 1) (𝓝 (F 1)) := hc.continuousWithinAt
    have hδ : ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c := self_mem_nhdsWithin
    obtain ⟨c,hc1,hc⟩ := (hδ.and (ht.eventually_lt_const hy)).exists
    obtain ⟨U,hu,hbound⟩ := X.second_upper hb j hc1
    filter_upwards [hu.eventually_lt_const hc,hbound] with n h1 h2
    exact lt_of_le_of_lt h2 h1

theorem along_normals (hb : 0 < b) : X.AlongNormals := by
  intro j
  have hh := (X.second_limit hb j).sub ((root_rate_zero b).mul_const (X.l j))
  rw [zero_mul,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [X.mass,X.units] with n h1 h2
  change _ = X.u n j ⬝ᵥ (removed (X.cap n j) *ᵥ X.u n j)
  rw [projected (h2 j),h1 j]
  ring

end Diagonal.Envelope.Cuts
