-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ZeroRowPSD
public import Diagonal.CrossingZeroBound
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace Diagonal.Transition.ZeroRow
open Envelope Crossing
variable {n : ℕ}

/-! Relative estimates for crossing intensity. At b=0 the unscaled
convergence of the diagonal error is insufficient. -/

theorem absolute_le (v : V n) : absoluteProjection v ≤ Real.sqrt (energy v) := by
  have hi : Good (fun x => |v ⬝ᵥ x|) := good_cont (by unfold dotProduct; fun_prop)
  have hj : Good (fun x => |v ⬝ᵥ x|^2) := good_cont (by unfold dotProduct; fun_prop)
  have he := Escape.weighted_sq (cube_isLaw n).integrable (cube_isLaw n).nonneg
    (u := fun x => |v ⬝ᵥ x|) hi hj
  simp only [sq_abs,(cube_isLaw n).mass,one_mul] at he
  have hh : (∫ x, (v ⬝ᵥ x)^2 * cube n x) = energy v / 3 := Match.cube_second v
  rw [hh] at he
  apply Real.le_sqrt_of_sq_le
  exact he.trans (by
    have : 0 ≤ energy v := by unfold energy; positivity
    linarith)

theorem absolute_add (u v : V n) :
    absoluteProjection (u+v) ≤ absoluteProjection u + absoluteProjection v := by
  have hi (w : V n) : Good (fun x => |w ⬝ᵥ x|) := good_cont (by unfold dotProduct; fun_prop)
  change avg (fun x => |(u+v) ⬝ᵥ x|) ≤ avg (fun x => |u ⬝ᵥ x|) + avg (fun x => |v ⬝ᵥ x|)
  rw [← avg_add (hi _) (hi _)]
  refine avg_mono (hi _) (good_cont (by unfold dotProduct; fun_prop)) (fun x _ => ?_)
  rw [add_dotProduct]
  exact abs_add_le _ _

def meanRows (M : Sq n) := ∑ i, absoluteProjection (M i)

theorem meanRows_le (M N : Sq n) :
    meanRows M ≤ meanRows N + Correction.rows (M-N) := by
  unfold meanRows Correction.rows
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : M i = N i + (M-N) i := by
    ext j
    simp only [Pi.add_apply,Matrix.sub_apply]
    ring
  rw [h]
  exact (absolute_add _ _).trans (add_le_add le_rfl (absolute_le _))

theorem meanRows_smul (a : ℝ) (M : Sq n) : meanRows (a • M) = |a| * meanRows M := by
  rw [meanRows,meanRows,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => absolute_smul a (M i)

theorem intensity_rows (P : Sq n) :
    avg (intensity P Finset.univ) = meanRows (Envelope.erase P Finset.univ) / 2 := by
  let M := Envelope.erase P Finset.univ
  have he : (fun x => intensity P Finset.univ x) = fun x =>
      (∑ i, |M i ⬝ᵥ x|) / 2 := by
    ext x
    rw [intensity_eq]
    rfl
  have hi := avg_sum Finset.univ (fun i x => |M i ⬝ᵥ x|)
    (fun i _ => good_cont (by unfold dotProduct; fun_prop))
  rw [show intensity P Finset.univ = _ from he]
  simp only [avg,div_mul_eq_mul_div,integral_div]
  exact congrArg (· / 2) hi

theorem total_eq (P : Sq n) : total P Finset.univ = Correction.rows P := rfl

theorem diag_eq (P : Sq n) : diagSum P Finset.univ = Correction.diagCost P := rfl

theorem rows_neg (M : Sq n) : Correction.rows (-M) = Correction.rows M := by
  simpa using Correction.rows_smul (-1) M

theorem rows_sub (P M : Sq n) :
    Correction.rows P ≤ Correction.rows (P-M) + Correction.rows M := by
  simpa only [sub_add_cancel] using Correction.rows_add (P-M) M

theorem row_error (P D : Sq n) {v r : ℝ} (hv : 0 < v) (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (hr : ‖P - (-v) • D‖ ≤ v * r) :
    Correction.rows (P - (-v) • D) ≤ Real.sqrt n * v * r ∧
    Correction.diagCost P ≤ Real.sqrt n * v * r + v ∧
    Correction.rows (Envelope.erase P Finset.univ - (-v) • D) ≤ 2 * (Real.sqrt n * v) * r + v := by
  let E := P - (-v) • D
  have hh : Correction.rows E ≤ Real.sqrt n * v * r := by
    rw [mul_assoc]
    exact (Correction.row_cost _).trans (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))
  have h1 : Correction.diagCost P ≤ Real.sqrt n * v * r + v := by
    have h := Correction.diag_cost_add E ((-v) • D)
    rw [show E + (-v) • D = P from sub_add_cancel _ _,Correction.diag_smul,
      abs_neg,abs_of_pos hv,diag_cost hd] at h
    exact h.trans (add_le_add ((Correction.diag_cost E).trans hh)
      (mul_le_of_le_one_right hv.le ht))
  have h2 := Correction.rows_add (Envelope.erase P Finset.univ-P) E
  rw [Correction.removed_diagonal,show Envelope.erase P Finset.univ-P+E =
    Envelope.erase P Finset.univ-(-v) • D by unfold E; abel] at h2
  exact ⟨hh,h1,by linarith only [h2,h1,hh]⟩

theorem total_bound (P D : Sq n) {v r : ℝ} (hv : 0 < v) (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (hr : ‖P - (-v) • D‖ ≤ v*r) (hr' : r ≤ 1) :
    total P Finset.univ ≤ 2 * (Real.sqrt n * v) := by
  have he := (row_error P D hv hd ht hr).1
  rw [total_eq]
  refine (rows_sub P ((-v) • D)).trans ?_
  rw [Correction.rows_smul,abs_neg,abs_of_pos hv]
  linarith only [he,mul_le_mul_of_nonneg_left (rows_le hd ht) hv.le,
    mul_le_of_le_one_right (show 0 ≤ Real.sqrt n*v by positivity) hr']

/-- The refined error in the first-moment approximation is retained
before converting from the near-frame scale to the infimum scale. -/
theorem crossing_bound (P D : Sq n) {v r : ℝ}
    (hv : 0 < v) (hd : D.PosSemidef) (ht : D.trace ≤ 1)
    (hr : ‖P - (-v) • D‖ ≤ v*r) (hr' : r ≤ 1)
    (hsmall : total P Finset.univ ≤ 1) :
    let a := Real.sqrt n * v
    1 - avg (zero P Finset.univ) ≤
      v * meanRows D / 2 + (2*a*r + v)/2 + crossingConst * (a*r+v+4*a^2) := by
  obtain ⟨_,hdiag,hoff⟩ := row_error P D hv hd ht hr
  have ht' := total_bound P D hv hd ht hr hr'
  have h1 := (abs_le.mp (relative_error P Finset.univ le_rfl hsmall)).2
  have he := meanRows_le (Envelope.erase P Finset.univ) ((-v) • D)
  rw [meanRows_smul,abs_neg,abs_of_pos hv] at he
  rw [intensity_rows,diag_eq] at h1
  have h2 := add_le_add hdiag (pow_le_pow_left₀ (total_nn _ _) ht' 2)
  dsimp only
  linarith only [h1,he,hoff,mul_le_mul_of_nonneg_left h2 crossingConst_pos.le]

end Diagonal.Transition.ZeroRow

