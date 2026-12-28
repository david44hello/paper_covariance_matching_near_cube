-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroCases

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
open Entries (r q)

/-- Cap data with the scale comparison retained even at the zero endpoint. -/
structure Endpoint (a t : ℕ → ℝ) (A : Basis) (f : Family) : Prop where
  small : Transition.small a
  moderate : Transition.moderate a
  tail : TwoCapFamily a t A f
  dist : ratio (fun n => d (f n)) a
  scale : Tendsto (fun n => Diagonal.scale n (a n)) atTop (𝓝 0)

namespace Endpoint

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} (h : Endpoint a t A f)
include h

theorem regime : Regime f 0 := by
  have hd := CapScale.small_of_ratio h.small h.dist
  refine ⟨?_,hd.2,CapScale.scale_of_ratio h.small h.scale h.dist⟩
  filter_upwards [cap_symmetry h.tail,hd.1] with n hn hp
  exact ⟨hn.1,hn.2.1,hp.1⟩

theorem pos : ∀ᶠ n in atTop, 0 < dimensionless f n := positive_scale h.regime
theorem tend : Tendsto (dimensionless f) atTop (𝓝 0) := h.regime.2.2

theorem entropy_pos : ∀ᶠ n in atTop, 0 < entropyScale (a n) := by
  filter_upwards [h.small.1] with n hn
  exact mul_pos hn.1 (Real.log_pos (one_lt_one_div hn.1 hn.2))

theorem scale_ratio : Tendsto (fun n => Diagonal.scale n (a n) / dimensionless f n)
    atTop (𝓝 1) := by
  have he := CapScale.entropyScale_ratio h.small h.dist
  unfold ratio at he
  have hi := he.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dimensionless,CapScale.scale_eq,CapScale.scale_eq,inv_div,
    mul_div_mul_left _ _ (by positivity : Real.sqrt n ≠ 0)]

theorem negligible : Tendsto (fun n => entropyScale (a n) / dimensionless f n)
    atTop (𝓝 0) := by
  refine (h.scale_ratio.div_atTop (sqrt_top (N := id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Diagonal.scale n (a n) / _ / Real.sqrt n = _
  rw [CapScale.scale_eq,div_right_comm, mul_div_cancel_left₀ _ (by positivity : Real.sqrt n ≠ 0)]

def loss (a t : ℕ → ℝ) (n : ℕ) := n * q a t n - r a t n

theorem loss_ratio : Tendsto (fun n => loss a t n / entropyScale (a n)) atTop (𝓝 2) := by
  have he := h.small.2.const_sub 1
  rw [sub_zero] at he
  have ht := (R_limit h.small h.moderate h.tail).div he one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.small.1, entry_identities h.small h.tail] with n hn hi
  simp only [Pi.div_apply,hi.1,loss]
  rw [div_right_comm, mul_div_cancel_left₀ _ (sub_pos.mpr hn.2).ne']

theorem loss_scaled :
    Tendsto (fun n : ℕ => Real.sqrt n * loss a t n / 2 / dimensionless f n) atTop (𝓝 1) := by
  have ht := (h.loss_ratio.mul h.scale_ratio).div_const 2
  rw [mul_one,div_self two_ne_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.entropy_pos,h.pos] with n he hp
  rw [CapScale.scale_eq]
  field_simp

theorem transverse :
    Tendsto (fun n : ℕ => n * r a t n / entropyScale (a n)) atTop (𝓝 (2 - 4/5)) := by
  have he := h.small.2.const_sub 1
  have hi := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_sub 1
  rw [sub_zero] at he hi
  have hT := trace_limit CapOrder.curvature h.small h.tail h.moderate
  have ht := (h.loss_ratio.sub (hT.div he one_ne_zero)).div hi one_ne_zero
  rw [div_one,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.small.1,entry_identities h.small h.tail,eventually_gt_atTop 1,h.entropy_pos]
    with n hn hi' hd hp
  have hd' : 1 < (n:ℝ) := by exact_mod_cast hd
  have ha := sub_pos.mpr hn.2
  have hx : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<n)).mpr hd')
  simp only [Pi.div_apply,loss,hi'.2]
  rw [div_eq_iff hx.ne']
  field_simp
  ring

theorem r_scaled :
    Tendsto (fun n : ℕ => n * r a t n / dimensionless f n) atTop (𝓝 0) := by
  have ht := h.transverse.mul h.negligible
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.entropy_pos] with n he
  exact div_mul_div_cancel₀ he.ne'

theorem sqrt_r_scaled :
    Tendsto (fun n : ℕ => Real.sqrt n * r a t n / dimensionless f n) atTop (𝓝 0) := by
  refine (h.r_scaled.div_atTop (sqrt_top (N:=id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ / Real.sqrt n = _
  rw [div_right_comm]
  congr 1
  rw [div_eq_iff (by positivity : Real.sqrt n ≠ 0),mul_right_comm (Real.sqrt n),
    ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem sqrt_q_scaled :
    Tendsto (fun n : ℕ => Real.sqrt n * (n * q a t n) / dimensionless f n) atTop (𝓝 2) := by
  have ht := (h.loss_scaled.const_mul 2).add h.sqrt_r_scaled
  rw [mul_one, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold loss
  ring

theorem q_scaled :
    Tendsto (fun n : ℕ => n * q a t n / dimensionless f n) atTop (𝓝 0) := by
  refine (h.sqrt_q_scaled.div_atTop (sqrt_top (N:=id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ / Real.sqrt n = _
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity : Real.sqrt n ≠ 0)]

theorem absolute_rates : Crossing.Rates (r a t) (q a t) 0 := by
  have hr := h.r_scaled.mul h.tend
  have hq := h.sqrt_q_scaled.mul h.tend
  rw [zero_mul] at hr
  refine ⟨hr.congr' ?_,hq.congr' ?_⟩ <;>
    filter_upwards [h.pos] with n hn <;> exact div_mul_cancel₀ _ hn.ne'

end Endpoint
end Diagonal.Transition.Crossing
