-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripSlope
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

/-- Exact volume, quantitative separation from both diagonals, and trace bound.
The parameter t is the slope in the (average, difference) coordinates of §9. -/
theorem oblique_estimates {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1/16)
    (ht : 0 < t) (ht' : t ≤ radius p/8) :
    SymmetricBody (slopeBand p t) ∧ slopeBand p t ⊆ Q 2 ∧
    volume.real (slopeBand p t) = p * 2^2 ∧
    t/256 ≤ p * deltaDist (uniform (slopeBand p t)) p ∧
    p * deltaDist (uniform (slopeBand p t)) p ≤ 2*t ∧
    p * Z (uniform (slopeBand p t)) ≤ 4 * radius p^2 * (1-radius p)^2 +
      262144 * p^2 * deltaDist (uniform (slopeBand p t)) p ^ 2 := by
  obtain ⟨_,_,hs,hq,hv,hl,hu,hz⟩ := slope_estimates hp hp' ht ht'
  refine ⟨hs,hq,hv,hl,hu,hz.trans ?_⟩
  apply add_le_add_right
  nlinarith only [pow_le_pow_left₀ (by positivity) hl 2]

/-- A quantitative cutoff valid for every real exponent less than two. -/
lemma overpower {c α : ℝ} (hc : 0 < c) (hα : α < 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 0 < x → x < η → 262144 * x^2 < c * x^α := by
  have hpos : 0 < 2-α := by linarith
  have hc' : 0 < c/262144 := by positivity
  refine ⟨(c/262144) ^ ((2-α)⁻¹), Real.rpow_pos_of_pos hc' _, ?_⟩
  intro x hx hx'
  have h := Real.rpow_lt_rpow hx.le hx' hpos
  rw [← Real.rpow_mul hc'.le, inv_mul_cancel₀ hpos.ne', Real.rpow_one,
    Real.rpow_sub hx, Real.rpow_two] at h
  have := (div_lt_iff₀ (Real.rpow_pos_of_pos hx α)).mp h
  linarith

/-- Reducing the volume exponent fails in dimension two, even with distance
bounded below by a positive absolute constant. -/
theorem sharp_volume {α p₀ c : ℝ} (hα : α < 2) (hp₀ : 0 < p₀) (hc : 0 < c) :
    ∃ p : ℝ, 0 < p ∧ p < p₀ ∧ p ≤ 1/16 ∧ ∃ K : Set (V 2),
      SymmetricBody K ∧ K ⊆ Q 2 ∧ volume.real K = p * 2^2 ∧
      1/4096 ≤ deltaDist (uniform K) p ∧
      p * Z (uniform K) < 4 * radius p^2 * (1-radius p)^2 +
        c * p^α * deltaDist (uniform K) p ^ 2 := by
  obtain ⟨η,hη,he⟩ := overpower hc hα
  obtain ⟨p,hp,hp'⟩ := exists_between (show 0 < min p₀ (min η (1/16)) by positivity)
  obtain ⟨hp₁,hp₂,hp₃⟩ := (lt_min_iff.mp hp').imp_right lt_min_iff.mp
  obtain ⟨hr,_,hrp⟩ := radius_facts hp (by linarith)
  obtain ⟨hs,hq,hv,hl,_,hz⟩ := oblique_estimates hp hp₃.le
    (show 0 < radius p/8 by positivity) le_rfl
  have hd : 1/4096 ≤ deltaDist (uniform (slopeBand p (radius p/8))) p := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith
  refine ⟨p,hp,hp₁,hp₃.le,_,hs,hq,hv,hd,hz.trans_lt ?_⟩
  exact add_lt_add_right (mul_lt_mul_of_pos_right (he p hp hp₂)
    (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hd))) _

/-- At every fixed small volume one can approach the diagonal through
oblique bands, defeating any smaller distance exponent. -/
theorem sharp_tv {β p c ε : ℝ} (hβ : β < 2) (hp : 0 < p) (hp' : p ≤ 1/16)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ K : Set (V 2), SymmetricBody K ∧ K ⊆ Q 2 ∧ volume.real K = p * 2^2 ∧
      0 < deltaDist (uniform K) p ∧ deltaDist (uniform K) p < ε ∧
      p * Z (uniform K) < 4 * radius p^2 * (1-radius p)^2 +
        c * p^2 * deltaDist (uniform K) p ^ β := by
  obtain ⟨η,hη,he⟩ := overpower hc hβ
  have hr := (radius_facts hp (by linarith)).1
  obtain ⟨t,ht,ht'⟩ := exists_between
    (show 0 < min (radius p/8) (p * min η ε / 2) by positivity)
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
  obtain ⟨hs,hq,hv,hl,hu,hz⟩ := oblique_estimates hp hp' ht ht₁.le
  let d := deltaDist (uniform (slopeBand p t)) p
  have hd : 0 < d := (mul_pos_iff_of_pos_left hp).mp (lt_of_lt_of_le (by positivity) hl)
  have hd' : d < min η ε := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    exact hu.trans_lt (by linarith)
  obtain ⟨hη',hε'⟩ := lt_min_iff.mp hd'
  refine ⟨_, hs, hq, hv, hd, hε', hz.trans_lt ?_⟩
  have h := mul_lt_mul_of_pos_left (he d hd hη') (sq_pos_of_pos hp)
  dsimp [d] at h
  linarith


/-- The intersection with the other diagonal has area at most 36 r².
In particular the TV distance tends to one uniformly over the indicated slopes. -/
theorem other_diagonal {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1/16) (ht : 0 < t)
    (ht' : t ≤ radius p/8) :
    volume.real (strip p (0 : Fin 2) 1 true ∩ slopeBand p t) ≤ 36 * radius p^2 ∧
    1-9*p ≤ tv (uniform (slopeBand p t)) (uniform (strip p 0 1 true)) := by
  obtain ⟨hr,hr',hrp⟩ := radius_facts hp (by linarith)
  obtain ⟨_,hw,hb,_,hv,_⟩ := slope_estimates hp hp' ht ht'
  let u : V 2 := fun _ => -3*radius p
  let v : V 2 := fun _ => 3*radius p
  have hs : strip p 0 1 true ∩ slopeBand p t ⊆ Icc u v := by
    intro x hx
    have hsum : |x 0 + x 1| ≤ 2*radius p := hx.1.2
    have hd : |(x 0 - x 1)/2 - t*((x 0 + x 1)/2)| ≤ slopeRadius p t := hx.2.2
    have ht1 : t ≤ 1 := by linarith
    have hv₁ : |t*((x 0 + x 1)/2)| ≤ radius p/2 := by
      rw [abs_mul, abs_of_pos ht, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_left hsum ht.le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hsum
    obtain ⟨h₃,h₄⟩ := abs_le.mp hd
    obtain ⟨h₅,h₆⟩ := abs_le.mp hv₁
    have hsq : t^2 ≤ radius p/2 := by nlinarith
    constructor <;> intro i <;> fin_cases i <;> norm_num [u,v] <;> linarith
  have hbox : volume.real (Icc u v) = 36 * radius p^2 := by
    have huv : u ≤ v := fun _ => by dsimp [u,v]; linarith
    rw [Measure.real, Real.volume_Icc_pi_toReal huv, Fin.prod_univ_two]
    dsimp [u,v]
    ring
  have harea := (measureReal_mono hs (isCompact_Icc.measure_lt_top.ne)).trans_eq hbox
  refine ⟨harea, ?_⟩
  have hd := strip_body hp (by linarith) (0 : Fin 2) 1 true
  have he := overlap hb.1 hd hv
    (model hp (by linarith) (show (0 : Fin 2) ≠ 1 by decide) true).1
  apply (mul_le_mul_iff_right₀ hp).mp
  have hrp' : radius p ≤ p := by nlinarith
  nlinarith only [he, harea, pow_le_pow_left₀ hr.le hrp' 2]

theorem slope_tendsto {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/16) :
    Tendsto (fun t => deltaDist (uniform (slopeBand p t)) p) (𝓝[>] 0) (𝓝 0) := by
  have hr := (radius_facts hp (by linarith)).1
  have hu : Tendsto (fun t : ℝ => 2*t/p) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.const_mul 2).div_const p
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ radius p/8 :=
    Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hsmall] with t h
    have hl := (oblique_estimates hp hp' h.1 h.2).2.2.2.1
    exact nonneg_of_mul_nonneg_right ((div_nonneg h.1.le (by norm_num)).trans hl) hp
  · filter_upwards [hsmall] with t h
    exact (le_div_iff₀' hp).mpr (oblique_estimates hp hp' h.1 h.2).2.2.2.2.1

end StripProof
end Diagonal
