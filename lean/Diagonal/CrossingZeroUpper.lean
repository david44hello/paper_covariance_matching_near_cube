-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroRows

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
open Entries (r q)
open LogConcaveEntropy278.Affine (mat)
namespace Endpoint

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} (h : Endpoint a t A f)
include h

theorem beta_scaled :
    Tendsto (fun n : ℕ => |(n:ℝ) * (beta (r a t n) - 1)| / dimensionless f n)
      atTop (𝓝 0) := by
  have ht := (h.absolute_rates.r_zero.const_add 1).sqrt.add_const 1
  rw [add_zero,Real.sqrt_one] at ht
  have he := (h.r_scaled.div ht (by norm_num)).abs
  rw [zero_div,abs_zero] at he
  refine he.congr' ?_
  filter_upwards [h.pos,h.absolute_rates.pos] with n hp hn
  simp only [Pi.div_apply]
  rw [div_right_comm,abs_div,abs_of_pos hp,beta]
  congr 2
  rw [div_eq_iff (by positivity : Real.sqrt (1+r a t n)+1 ≠ 0)]
  nlinarith only [congrArg ((n:ℝ)* ·) (Real.sq_sqrt hn.1.le)]

def jump (a t : ℕ → ℝ) (n : ℕ) := drift n (r a t n) (q a t n)

theorem drift_scaled :
    Tendsto (fun n : ℕ => Real.sqrt n * |jump a t n| / dimensionless f n) atTop (𝓝 1) := by
  have h1 := h.absolute_rates.r_zero.const_add 1
  have ht := h1.sqrt.add ((h1.sub h.absolute_rates.nq).sqrt)
  rw [add_zero,sub_zero,Real.sqrt_one] at ht
  have he := (h.sqrt_q_scaled.div ht (by norm_num)).abs
  rw [show |(2:ℝ)/(1+1)| = 1 by norm_num] at he
  refine he.congr' ?_
  filter_upwards [h.pos,h.absolute_rates.pos] with n hp hn
  have hz := Real.sqrt_pos.mpr hn.1
  simp only [Pi.div_apply]
  rw [div_right_comm,abs_div,abs_of_pos hp,
    show Real.sqrt n * |jump a t n| = |Real.sqrt n * jump a t n| by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]]
  congr 2
  rw [jump,drift,alpha,beta,div_eq_iff (by positivity :
    Real.sqrt (1+r a t n)+Real.sqrt (1+r a t n - n*q a t n) ≠ 0),
    mul_assoc,mul_comm (_ - _),← sq_sub_sq,Real.sq_sqrt hn.1.le,Real.sq_sqrt hn.2.le]
  ring

theorem jump_small :
    Tendsto (fun n => |jump a t n| / dimensionless f n) atTop (𝓝 0) := by
  refine (h.drift_scaled.div_atTop (sqrt_top (N := id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ / Real.sqrt n = _
  rw [div_right_comm,mul_div_cancel_left₀ _ (by positivity : Real.sqrt n ≠ 0)]

theorem identity_regular :
    ∀ᶠ n in atTop, let P := perturb (A n) (ident n)
      form P (beta (r a t n) - 1) (jump a t n) ∧
      gramForm P (r a t n) (q a t n) ∧ total P Finset.univ ≤ 2 * dimensionless f n := by
  have ht := h.beta_scaled.add h.drift_scaled
  rw [zero_add] at ht
  filter_upwards [h.tail, Entries.eq_gram h.small h.tail, h.pos,h.absolute_rates.pos,
    ht.eventually_le_const (by norm_num : (1:ℝ) < 2),eventually_gt_atTop 0]
    with n hn he hp hpos hh hd
  let P := perturb (A n) (ident n)
  have hform : form P (beta (r a t n) - 1) (jump a t n) := by
    have hs : ∀ i j, (mat (A n).symm * mat (A n).symm : Sq n) i j =
        (1+r a t n) * (1 : Sq n) i j - q a t n := by
      rw [root_square hn.2.2.2.1]
      exact he
    intro i j
    unfold P perturb
    rw [ident_mat,Matrix.mul_one,Matrix.sub_apply,
      spectral (root_pd hn.2.2.1) hd hs hpos.1 hpos.2]
    unfold jump; ring
  refine ⟨hform,?_,?_⟩
  · intro i j
    rw [gram hn.2.2.1 hn.2.2.2.1 (ident_orth n)]
    exact he i j
  · rw [← add_div, div_le_iff₀ hp] at hh
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => form_row hform i).trans
      ((le_of_eq ?_).trans hh)
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul,
      Nat.abs_cast,mul_add]
    congr 1
    rw [← mul_div_assoc,div_eq_iff (by positivity : Real.sqrt n ≠ 0),mul_right_comm (Real.sqrt n),
      ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Direct identity-frame upper bound for the examples. No global
small-crossing estimate for arbitrary log-concave laws is required. -/
theorem upper_distance : upper 0 (distance f 0) := by
  have ht := ((h.drift_scaled.mul axis_limit).div_const 2).add
    (h.jump_small.add (h.negligible_rem 2))
  rw [one_mul,mul_div_cancel_left₀ _ two_ne_zero,zero_add,add_zero] at ht
  intro ε hε
  filter_upwards [h.identity_regular,h.pos,(cap_law h.tail).2,h.compare 2,
    ht.eventually_le_const (lt_add_of_pos_right _ hε),eventually_gt_atTop 0]
    with n hi hp hl he hh hn
  obtain ⟨hform,hg,hK⟩ := hi
  have hm := (matched_iff hl.2.1 _).mpr (ident_orth n)
  have hv := (abs_le.mp (he _ hm _ hg (hit_eq _ _) hK).2).2
  have hd : dc (f n) ≤ tv (f n) (reference (ident n)) :=
    ciInf_le (f := fun B : {B : Frame n // Matched (f n) B} => tv (f n) (reference B.val))
      ⟨0,by rintro _ ⟨B,rfl⟩; exact tv_nonneg _ _⟩ ⟨ident n,hm⟩
  simp only [distance,cost,ite_true]
  refine le_trans ?_ hh
  rw [div_le_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']
  have h1 := form_intensity hform hn
  have h2 : Real.sqrt n * |jump a t n| / dimensionless f n * absoluteProjection (axis n) / 2 *
      dimensionless f n = Real.sqrt n * |jump a t n| * absoluteProjection (axis n) / 2 := by
    field_simp
  linarith only [hv,hd,h1,h2]

end Endpoint
end Diagonal.Transition.Crossing
