-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingMass
public import Diagonal.CrossingRoot

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
open Entries (r q)
variable {a t : ℕ → ℝ} {A : Basis} {f : Family} {b : ℝ}

theorem entry_identities (ha : Transition.small a) (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, R n (t n) = (1-a n) * (n * q a t n - r a t n) ∧
      T n (t n) = (1-a n) * (n * (q a t n - r a t n)) := by
  filter_upwards [Entries.eq_gram ha h,h,eventually_gt_atTop 0] with n hn hh hd
  have he (i j : Fin n) : (1 - M n (t n)) i j =
      q a t n - r a t n * (1:Sq n) i j := by
    rw [Matrix.sub_apply,hn]; ring
  rw [projection_eq hd hh.1 hh.2.1,trace_eq hh.1 hh.2.1]
  simp only [defect,Matrix.trace,Matrix.diag_apply,he,Matrix.one_apply,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  constructor <;> field_simp

theorem leading_rates (ha : Transition.small a) (hb : 0 < b)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b))
    (h : TwoCapFamily a t A f) :
    Crossing.Rates (r a t) (q a t) b := by
  have hm := TransitionRatio.tendsto_log_inv_div_nat (ha.1.mono fun _ h => h.1) ha.2 hb hs
  have hR := R_limit ha hm h
  have ht : Tendsto (fun n => T n (t n)) atTop (𝓝 0) := by
    have hz := (order_zero ha).const_mul 54
    rw [mul_zero] at hz
    refine squeeze_zero' ?_ ?_ hz
    · filter_upwards [good ha h] with n hg
      linarith only [hg.bound.1,hg.nonneg,hg.bound.2.2.2.1]
    exact (good ha h).mono fun _ hg => hg.bound.2.2.1
  have hr : Tendsto (fun n : ℕ => Real.sqrt n * (n*q a t n - r a t n)) atTop (𝓝 (2*b)) := by
    have he := ha.2.const_sub 1
    rw [sub_zero] at he
    have hh := (hR.mul hs).div he one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [ha.1,entry_identities ha h] with n hn hi
    have he' : 0 < entropyScale (a n) := mul_pos hn.1 (Real.log_pos ((one_lt_div hn.1).mpr hn.2))
    have hp := sub_pos.mpr hn.2
    simp only [Pi.div_apply]
    rw [hi.1,show scale n (a n) = Real.sqrt n * entropyScale (a n) by unfold scale entropyScale; ring]
    field_simp

  have hu : Tendsto (fun n : ℕ => n*q a t n - r a t n) atTop (𝓝 0) := by
    refine (hr.div_atTop (sqrt_top (N:=id) tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)

  have ho : Tendsto (fun n : ℕ => n*r a t n) atTop (𝓝 0) := by
    have he := ha.2.const_sub 1
    have hi := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_sub 1
    rw [sub_zero] at he hi
    have hh := (hu.sub (ht.div he one_ne_zero)).div hi one_ne_zero
    rw [zero_div,sub_zero,zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [ha.1,entry_identities ha h,eventually_gt_atTop 1] with n hn hm' hd
    have hd' : 1 < (n:ℝ) := by exact_mod_cast hd
    have hp := sub_pos.mpr hn.2
    have hx : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<n)).mpr hd')
    simp only [Pi.div_apply]
    rw [hm'.2,mul_div_cancel_left₀ _ hp.ne',div_eq_iff hx.ne']
    field_simp
    ring
  have hv : Tendsto (fun n : ℕ => Real.sqrt n * r a t n) atTop (𝓝 0) := by
    refine (ho.div_atTop (sqrt_top (N:=id) tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change _ / Real.sqrt n = _
    rw [div_eq_iff (by positivity : Real.sqrt n ≠ 0),mul_right_comm (Real.sqrt n),
      ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨ho,?_⟩
  simpa only [mul_sub,sub_add_cancel,add_zero] using hr.add hv

end Diagonal.Transition.Crossing
