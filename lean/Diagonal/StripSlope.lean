-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripExamples
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

/-- The half-width for a given slope in (average, difference) coordinates. -/
def slopeRadius (p t : ℝ) := 1 - (1-radius p)*Real.sqrt (1-t^2)

/-- The actual family used in the last part of §9, in the paper's coordinates. -/
def slopeBand (p t : ℝ) : Set (V 2) :=
  Q 2 ∩ {x | |(x 0 - x 1)/2 - t*((x 0 + x 1)/2)| ≤ slopeRadius p t}

variable {p t : ℝ}

lemma slope_params {r d : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (ht : 0 < t)
    (ht' : t ≤ r/8) (hd : 0 < d) (hd' : d^2 = 1-t^2) :
    r ≤ 1 - (1-r)*d ∧ 1 - (1-r)*d ≤ r + t^2 ∧
    t/2 ≤ (1-r)/d * (1+t) - (1-r) ∧ (1-r)/d * (1+t) - (1-r) ≤ t := by
  have hdu : d ≤ 1 := by nlinarith
  have hdl : 1-t^2 ≤ d := by nlinarith
  have hz : 0 < 1-r := by linarith
  have hdz : 1-r ≤ (1-r)/d := (le_div_iff₀ hd).mpr (by nlinarith)
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hdl hz.le, mul_nonneg hr.le (sq_nonneg t)]
  · nlinarith [mul_le_mul_of_nonneg_right hdz ht.le]
  · rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ hd]
    have hm : (1-r+t)*t ≤ r := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hm ht.le,
      mul_le_mul_of_nonneg_left hdl (show 0 ≤ t+(1-r) by linarith)]

lemma slope_conversion (hp : 0 < p) (hp' : p ≤ 1/16)
    (ht : 0 < t) (ht' : t ≤ radius p/8) :
    radius p ≤ slopeRadius p t ∧ slopeRadius p t ≤ radius p + t^2 ∧
      ∃ u, t/2 ≤ u ∧ u ≤ t ∧ slopeBand p t = oblique p u := by
  obtain ⟨hr,hr',he⟩ := radius_facts hp (by linarith)
  have hr1 : radius p ≤ 1/16 := by nlinarith
  let d := Real.sqrt (1-t^2)
  have hdt : 0 < 1-t^2 := by nlinarith
  have hd : 0 < d := Real.sqrt_pos.mpr hdt
  have hd' : d^2 = 1-t^2 := Real.sq_sqrt hdt.le
  obtain ⟨hl,hu,h1,h2⟩ := slope_params hr hr1 ht ht' hd hd'
  let k := (1-radius p)/d
  let u := k*(1+t)-(1-radius p)
  have hk : 0 < k := div_pos (by linarith) hd
  have hkd : k*d = 1-radius p := div_mul_cancel₀ _ hd.ne'
  have hmul : (k*(1+t)) * (k*(1-t)) = (1-radius p)^2 := by
    calc
      _ = k^2 * (1-t^2) := by ring
      _ = _ := by rw [← hd', ← mul_pow, hkd]
  have hw : width (k*(1+t)) (k*(1-t)) = (2*k) * slopeRadius p t := by
    unfold width
    rw [mul_assoc 2, hmul, slopeRadius]
    change _ = 2*k*(1-(1-radius p)*d)
    linear_combination 2*(1-radius p)*hkd
  refine ⟨hl,hu,u,h1,h2,?_⟩
  have hA : 1-radius p+u = k*(1+t) := by dsimp [u]; ring
  rw [oblique, hA, show (1-radius p)^2 / (k*(1+t)) = k*(1-t) by
    rw [div_eq_iff (by positivity), mul_comm]; exact hmul.symm]
  ext x
  simp only [slopeBand, band, orient, mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true, ite_false]
  rw [hw, show k*(1-t)*x 0 + k*(1+t)* -x 1 =
    (2*k) * ((x 0-x 1)/2 - t*((x 0+x 1)/2)) by ring,
    abs_mul, abs_of_pos (show 0 < 2*k by positivity),
    mul_le_mul_iff_right₀ (show 0 < 2*k by positivity)]

/-- The width correction is quadratic. These inequalities hold for the full
slope range stated in §9, including the endpoint used for volume sharpness. -/
theorem slope_estimates (hp : 0 < p) (hp' : p ≤ 1/16)
    (ht : 0 < t) (ht' : t ≤ radius p/8) :
    radius p ≤ slopeRadius p t ∧ slopeRadius p t ≤ radius p + t^2 ∧
    SymmetricBody (slopeBand p t) ∧ slopeBand p t ⊆ Q 2 ∧
    volume.real (slopeBand p t) = p*2^2 ∧
    t/256 ≤ p * deltaDist (uniform (slopeBand p t)) p ∧
    p * deltaDist (uniform (slopeBand p t)) p ≤ 2*t ∧
    p * Z (uniform (slopeBand p t)) ≤ 4*radius p^2*(1-radius p)^2 + 4*t^2 := by
  obtain ⟨hl,hu,u,h1,h2,he⟩ := slope_conversion hp hp' ht ht'
  have h := tilt_facts hp hp' (show 0 < u by linarith) (h2.trans ht')
  rw [he]
  refine ⟨hl,hu,h.body,inter_subset_left,h.volume_eq,?_,?_,?_⟩
  · exact (show t/256 ≤ u/128 by linarith).trans h.dd_lower
  · exact h.dd_upper.trans (by linarith)
  · exact h.excess.trans (by nlinarith)

end StripProof
end Diagonal
