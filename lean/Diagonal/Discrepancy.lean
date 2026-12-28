-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CentralExpansion

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof

variable {q : ℝ → ℝ → ℝ} {p r : ℝ}

theorem profile_height (hr : 0 < r) (hr' : r ≤ 1/2)
    (hm : 0 < innerMass q r) (hm' : innerMass q r ≤ 4*r)
    (E : Affinity.Expansion (rescaled q r) 400000000 (2 * innerDeficit q r))
    (hd : 2 * innerDeficit q r ≤ 1 / 10^16) :
    ∀ᵐ u ∂volume.restrict (core (1-r)), marginal q u ≤ 12*r := by
  have hb : 0 < 1-r := by linarith
  filter_upwards [scaled_ae hb] with x hx
  have he := scalar_max E hd hx
  rw [rescaled_identity hb hm hx]
  have hfm : innerMass q r / (2 * (1-r)) ≤ 4*r :=
    (div_le_self hm.le (by linarith : 1 ≤ 2*(1-r))).trans hm'
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ innerMass q r / (2*(1-r)) by positivity),hfm]

theorem discrepancy_point (hr : r ≤ 1/2)
    (hm : 0 < innerMass q r) (hm' : innerMass q r ≤ 2*p)
    (hMass : innerMass q r = 4*r*(1-r) + capMass q r)
    (hD : 0 ≤ capMass q r) {x : ℝ} (hx : |x/(1-r)| < 1) :
    (marginal q x - 2*r)^2 ≤
      8 * p^2 * osc (rescaled q r) (x/(1-r)) + 2 * capMass q r ^ 2 := by
  have hb : 0 < 1-r := by linarith
  let a := innerMass q r / (2 * (1-r))
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 2*p := (div_le_self hm.le (by linarith : 1 ≤ 2*(1-r))).trans hm'
  have he : a - 2*r = capMass q r / (2*(1-r)) := by
    unfold a
    rw [hMass]
    field_simp
    ring
  have hδ : (a-2*r)^2 ≤ capMass q r ^ 2 := by
    rw [he]
    exact pow_le_pow_left₀ (by positivity) (div_le_self hD (by linarith)) _
  let y := 2 * rescaled q r (x/(1-r)) - 1
  have hxy : marginal q x - 2*r = a*y + (a-2*r) := by
    rw [rescaled_identity hb hm hx]
    unfold a y
    ring
  rw [hxy]
  change _ ≤ 8 * p^2 * y^2 + 2 * capMass q r ^ 2
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha ha' 2) (sq_nonneg y)
  linarith only [hs, hδ, sq_nonneg (a*y - (a-2*r))]

theorem discrepancy_intermediate (hp : 0 < p) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hm : 0 < innerMass q r) (hm' : innerMass q r ≤ 2*p)
    (hMass : innerMass q r = 4*r*(1-r) + capMass q r)
    (hD : 0 ≤ capMass q r)
    (hprof : IntegrableOn (fun x => (marginal q x - 2*r)^2) (core (1-r)))
    (hl : OneDim.Law (rescaled q r))
    (E : Affinity.Expansion (rescaled q r) 400000000 (2 * innerDeficit q r))
    (hd : 2 * innerDeficit q r ≤ 1 / 10^16) :
    discrepancy q r ≤ 8 * p^2 * (68*400000000*(2*innerDeficit q r)) + 4*capMass q r^2 := by
  have hb : 0 < 1-r := by linarith
  have hb' : 1-r ≤ 1 := by linarith
  obtain ⟨hi,hbnd⟩ := osc_scaled hl E hd hb hb'
  let F := fun x => osc (rescaled q r) (x/(1-r))
  let D := capMass q r
  have hi' : IntegrableOn (fun x => 8*p^2*F x) (core (1-r)) := hi.const_mul _
  have hc : IntegrableOn (fun _ => 2*D^2) (core (1-r)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  calc
    _ ≤ ∫ x in core (1-r), 8*p^2*F x + 2*D^2 := by
      refine integral_mono_ae hprof (hi'.add hc) ?_
      filter_upwards [scaled_ae hb] with x hx
      exact discrepancy_point hr' hm hm' hMass hD hx
    _ ≤ _ := by
      rw [integral_add hi' hc, integral_const_mul, setIntegral_const, smul_eq_mul]
      have hmS : volume.real (core (1-r)) ≤ 2 := by
        rw [core,Real.volume_real_Icc_of_le (by linarith)]
        linarith
      exact add_le_add (mul_le_mul_of_nonneg_left hbnd (by positivity)) (by
        unfold D
        linarith only [mul_le_mul_of_nonneg_right hmS (sq_nonneg (capMass q r))])

def profileConstant : ℝ := 11000000000000

theorem discrepancy_bound {A : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hD : 0 ≤ capMass q r) (hD' : capMass q r ≤ 2*p^2)
    (hdef : 0 ≤ innerDeficit q r) (hl : (1/24:ℝ)*(capMass q r + p*innerDeficit q r) ≤ A)
    (h : discrepancy q r ≤ 8 * p^2 * (68*400000000*(2*innerDeficit q r)) +
      4*capMass q r^2) :
    discrepancy q r ≤ profileConstant * p * A := by
  have hd : capMass q r ≤ 2*p := by nlinarith only [hp,hp',hD']
  have ht := mul_le_mul_of_nonneg_right hd hD
  have hs := mul_le_mul_of_nonneg_left hl hp.le
  unfold profileConstant
  linarith only [h,ht,hs,mul_nonneg hp.le hD,mul_nonneg (sq_nonneg p) hdef]

end PeakProof
end Diagonal
