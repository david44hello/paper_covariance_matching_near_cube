-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBound
public import Diagonal.MatchRows
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix


namespace Envelope

variable {n : ℕ} {b : ℝ}

/-- Each row contributes at most its Euclidean length to the average
absolute shift. Uses the cube linear-form calculation from §11. -/
theorem shift_rows (R L : Sq n) :
    (∫ x, cube n x * |shifts R x - shifts L x|) ≤ ∑ i, rowLen (R - L) i := by
  let g (i : Fin n) (x : V n) := |Match.lin ((R-L) i) x| * cube n x
  have hi (i) : Integrable (g i) := Match.cube_product_int (Match.lin_cont _).abs
  have h (x : V n) : cube n x * |shifts R x - shifts L x| ≤ ∑ i, g i x := by
    unfold g
    rw [← Finset.sum_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ ((cube_isLaw _).nonneg x)
    rw [shifts, shifts, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    change abs (|(R *ᵥ x) i| - |(L *ᵥ x) i|) ≤ |((R - L) *ᵥ x) i|
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    exact abs_abs_sub_abs_le _ _
  refine (integral_mono (cube_test (g := fun x => |shifts R x - shifts L x|) (by fun_prop))
    (integrable_finsetSum Finset.univ (fun i _ => hi i)) h).trans ?_
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => Match.cube_first_abs ((R - L) i)

/-- Purely geometric version of the remaining rotation construction. -/
def RowRotations (b : ℝ) : Prop :=
  ∀ (f : Laws) (T : Bases) (D : Matrices), Regime f b → Approx b f T D →
  ∀ (N : Dims), Goes N → ∀ k (B : ∀ i, Blocks (N i) k) (q : V k) (C : Sq k)
    (ε : ℝ), 0 ≤ ε → (∀ j, 0 < q j) → C.PosSemidef → C.trace ≤ 1 →
    Fits (N := N) D B q C ε → ∀ W : Skew k, ∃ A : ∀ i, Frame (N i),
      (∀ᶠ i in atTop, Matched (f (N i)) (A i)) ∧
      Regular (N := N) (fun i => perturb (T (N i)) (A i)) (fun _ => Finset.univ) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
        let R := erase (perturb (T (N i)) (A i)) Finset.univ
        let L := (-b / Real.sqrt (N i)) • (B i).lift (C + W.val)
        ∑ j, rowLen (R - L) j ≤ 10 * b * ε + δ

theorem rotations_of_rows (h : RowRotations b) : Rotations b := by
  intro f T D hf ha N hN k B q C ε hε hq hC ht hfit W
  obtain ⟨A,hm,hr,he⟩ := h f T D hf ha N hN k B q C ε hε hq hC ht hfit W
  exact ⟨A,hm,hr,fun δ hδ => (he δ hδ).mono fun _ hi => (shift_rows _ _).trans hi⟩

end Envelope
end Diagonal

