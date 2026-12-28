-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapExistence
public import Diagonal.LinearCore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open Matrix
variable {n : ℕ}

def foldWeight (n : ℕ) : Density n :=
  fun x => if 0 ≤ diagProj x then cube n x else -cube n x

def absoluteProjection (w : V n) := ∫ x, |w ⬝ᵥ x| * cube n x

theorem fold_int (n : ℕ) : Integrable (foldWeight n) := by
  have h := (cube_isLaw n).integrable
  have hm : MeasurableSet {x : V n | 0 ≤ diagProj x} :=
    measurableSet_le measurable_const (by unfold diagProj; fun_prop)
  refine ((h.indicator hm).sub (h.indicator hm.compl)).congr (ae_of_all _ fun x => ?_)
  by_cases hx : 0 ≤ diagProj x <;> simp [hx,foldWeight]

theorem fold_support (n : ℕ) : OnCube (foldWeight n) := by
  intro x hx
  simp [foldWeight, cube_off_Q x hx]

theorem fold_eq (n : ℕ) (i j : Fin n) :
    mean (foldWeight n) i = mean (foldWeight n) j := by
  let e := Equiv.swap j i
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have he (x : V n) (k : Fin n) : T x (e k) = x k :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x k
  have hq (x : V n) : T x ∈ Q n ↔ x ∈ Q n := by
    constructor
    · intro h k
      exact (he x k) ▸ h (e k)
    · intro h l
      obtain ⟨k, rfl⟩ := e.surjective l
      rw [he]
      exact h k
  have hd (x : V n) : diagProj (T x) = diagProj x := by
    unfold diagProj
    rw [← Equiv.sum_comp e (T x)]
    simp only [he]
  have hc (x : V n) : cube n (T x) = cube n x := by
    by_cases hx : x ∈ Q n
    · rw [cube_eq_on ((hq x).mpr hx), cube_eq_on hx]
    · rw [cube_off_Q _ (mt (hq x).mp hx), cube_off_Q _ hx]
  have ht (x : V n) : T x i = x j := by
    simpa only [show e j = i from Equiv.swap_apply_left _ _] using he x j
  unfold mean
  rw [← hT.integral_comp' (fun x => x i * foldWeight n x)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [ht,foldWeight,hd,hc])

theorem fold_proj (hn : 0 < n) (w : V n) :
    Linear.proj w (foldWeight n) =
      (axis n ⬝ᵥ w) * Linear.proj (axis n) (foldWeight n) := by
  let k : Fin n := ⟨0,hn⟩
  let m := mean (foldWeight n) k
  have hm (i : Fin n) : mean (foldWeight n) i = m := fold_eq n _ _
  have h : Linear.proj (axis n) (foldWeight n) = Real.sqrt n * m := by
    simp only [Linear.proj, Linear.dot, axis, hm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h, axis_apply, diagProj]
  simp only [Linear.proj, Linear.dot, hm, ← Finset.sum_mul]
  field_simp

/-- The cube projection lower bound in the small-parameter sharpness proof.
Testing against the sign of the diagonal sum gives the conditional Jensen bound. -/
theorem projection_lower (hn : 0 < n) (w : V n) :
    |axis n ⬝ᵥ w| * absoluteProjection (axis n) ≤ absoluteProjection w := by
  have h (v : V n) : Linear.proj v (foldWeight n) = ∫ x, (v ⬝ᵥ x) * foldWeight n x :=
    Linear.proj_eq (fold_int n) (fold_support n) v
  have he : Linear.proj (axis n) (foldWeight n) = absoluteProjection (axis n) := by
    rw [h]
    apply integral_congr_ae
    filter_upwards with x
    rw [axis_apply]
    unfold foldWeight
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by linarith), neg_mul, mul_neg]
  have ha : 0 ≤ absoluteProjection (axis n) :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) ((cube_isLaw n).nonneg x)
  rw [← abs_of_nonneg ha, ← abs_mul, ← he, ← fold_proj hn, h]
  refine abs_integral_le_integral_abs.trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_mul]
  unfold foldWeight
  split <;> simp only [abs_neg, abs_of_nonneg ((cube_isLaw n).nonneg x)]

end Transition
end Diagonal
