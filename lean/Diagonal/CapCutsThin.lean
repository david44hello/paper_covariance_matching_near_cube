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

theorem root_rate_zero (b : ℝ) : Tendsto (fun n : ℕ => Real.sqrt n * rate b n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((tendsto_const_nhds (x:=2*b)).div_atTop hl).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [rate]
  field_simp

theorem narrow {v : V n} {K L x d : ℝ}
    (hk : 1 ≤ K) (hl : 0 < L) (h0 : 0 ≤ d) (h1 : d ≤ 1)
    (hx : x ≤ 2*K) (hpos : 0 < prob v (3*K))
    (hlog : -10 < Real.log (prob v (3*K)) / L) :
    prob v x - prob v (x+d) ≤ 10*(L/K)*prob v x := by
  have hk' : 0 < K := by linarith
  let t := d / K
  have ht : 0 ≤ t := div_nonneg h0 hk'.le
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_iff₀ hk').mpr (by linarith))
  have hd : t*K = d := div_mul_cancel₀ _ hk'.ne'
  let y := (1-t)*x + t*(3*K)
  have hy : x+d ≤ y := by
    unfold y
    linarith only [hd,mul_le_mul_of_nonneg_left hx ht]
  have hp := hpos.trans_le (prob_anti v (show x ≤ 3*K by linarith))
  have hp' : prob v x ≤ 1 :=
    (setIntegral_le_integral (cube_isLaw n).integrable
      (Eventually.of_forall (cube_isLaw _).nonneg)).trans_eq (cube_isLaw _).mass
  have hc := prob_lc v
  have hpy : 0 < prob v y :=
    hc.1 (x:=x) (y:=3*K) hp hpos ht' ht (by ring)
  have hs := hc.2 (x:=x) (y:=3*K) hp hpos ht' ht (by ring)
  change (1-t)*Real.log (prob v x) + t*Real.log (prob v (3*K)) ≤ Real.log (prob v y) at hs
  rw [lt_div_iff₀ hl] at hlog
  have htL : t*L ≤ L/K := by
    rw [show t*L = d*(L/K) by unfold t;ring]
    exact mul_le_of_le_one_left (by positivity) h1
  have hv : Real.exp (-(10*(L/K))) * prob v x ≤ prob v y := by
    rw [← Real.log_le_log_iff (by positivity) hpy,Real.log_mul (Real.exp_pos _).ne' hp.ne',
      Real.log_exp]
    linarith only [hs,htL,mul_le_mul_of_nonneg_left hlog.le ht,
      mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos hp.le hp')]
  linarith only [hv,prob_anti v hy,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(10*(L/K)))) hp.le]

variable (X : Cuts b M B)

theorem thin (hb : 0 < b) : X.Thin := by
  intro L hL j
  have ha := (nominal hb).1
  have hm := (nominal hb).2.1
  have h := (X.normal_rate hb j (by norm_num : (0:ℝ)<3))
  have hd := (root_rate_zero b).mul_const L
  rw [zero_mul] at hd
  let D := fun n => (∫ x in X.cap n j, cube n x) - ∫ x in X.enlarged L n j, cube n x
  have hnn : ∀ᶠ n in atTop, 0 ≤ D n / rate b n := by
    filter_upwards [rate_pos hb] with n hn
    apply div_nonneg _ hn.le
    exact sub_nonneg.mpr (setIntegral_mono_set (cube_isLaw n).integrable.integrableOn
      (Eventually.of_forall (cube_isLaw _).nonneg) (Eventually.of_forall
      (show X.enlarged L n j ⊆ X.cap n j from fun x hx =>
        lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hL hn.le)) hx)))
  have hu := (w_zero ha hm).const_mul (10*X.l j)
  rw [mul_zero] at hu
  refine squeeze_zero' hnn ?_ hu
  rcases (X.nonneg j).eq_or_lt with hj|hj
  · filter_upwards [X.mass,rate_pos hb] with n hn hp
    have hh := hn j
    rw [hh,← hj,zero_mul,mul_zero,zero_mul,div_le_iff₀ hp,zero_mul]
    linarith [show 0 ≤ ∫ x in X.enlarged L n j, cube n x from integral_nonneg (cube_isLaw _).nonneg]
  filter_upwards [X.levels,rate_pos hb,X.loc_upper hb hj (by norm_num : (1:ℝ)<2),h.pos,
    h.lim.eventually_const_lt (by norm_num : (-10:ℝ) < -(3^2)),
    (ell_top ha).eventually (eventually_gt_atTop 0),(k_top ha).eventually (eventually_ge_atTop 1),
    hd.eventually_le_const zero_lt_one,eventually_gt_atTop 0,X.loc_mass]
    with n ht hp hx hp3 hl he hk hδ hn hloc
  have hδ' : Real.sqrt n * (L*rate b n) ≤ 1 := by linarith
  have hh := narrow hk he (show 0 ≤ Real.sqrt n * (L*rate b n) by positivity)
    hδ' hx.le hp3 hl
  change (tail (X.u n j) (X.s n j) - tail (X.u n j) (X.s n j + L*rate b n)) / rate b n ≤ _
  rw [tail_prob hn _ (ht j).1.le,tail_prob hn _ (add_nonneg (ht j).1.le (mul_nonneg hL hp.le)),
    mul_add,div_le_iff₀ hp]
  have h1 := congrArg (fun t => 10*w (rate b) n*t) (hloc j)
  unfold loc at h1 hh
  unfold w at *
  linarith only [hh,h1]

end Diagonal.Envelope.Cuts
