-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Prediction
public import Diagonal.PriceProduct

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Prediction
open Affinity
variable {n : ℕ}

/-- The i-th prediction depends only on coordinates strictly before i. -/
def forecast (a : Coeff n) (i : Fin n) (x : V n) := ∑ j : Past i, a i j * x j.val

def bet (a : Coeff n) (i : Fin n) (x : V n) :=
  3 * (x i * forecast a i x) - (3/2) * forecast a i x ^ 2

def wealth (a : Coeff n) (S : Finset (Fin n)) (x : V n) :=
  Real.exp (∑ i ∈ S, bet a i x) * cube n x

theorem forecast_cont (a : Coeff n) (i : Fin n) : Continuous (forecast a i) := by
  unfold forecast
  fun_prop

theorem bet_cont (a : Coeff n) (i : Fin n) : Continuous (bet a i) := by
  have := forecast_cont a i
  unfold bet
  fun_prop

theorem wealth_int (a : Coeff n) (S : Finset (Fin n)) : Integrable (wealth a S) :=
  Transition.Tilt.cube_int (h := fun x => Real.exp (∑ i ∈ S, bet a i x))
    (continuous_finsetSum _ (fun i _ => bet_cont a i)).rexp

theorem forecast_prefix (a : Coeff (n+1)) (i j : Fin (n+1)) (h : j ≤ i) (y : V n) (t : ℝ) :
    forecast a j (i.insertNth t y) = forecast a j (i.insertNth 0 y) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (l.property.trans_le h).ne
  simp only [← hk,Fin.insertNth_apply_succAbove]

theorem previous_sum (a : Coeff (n+1)) (i : Fin (n+1)) (S : Finset (Fin (n+1)))
    (h : ∀ j ∈ S, j < i) (y : V n) (t : ℝ) :
    (∑ j ∈ S, bet a j (i.insertNth t y)) = ∑ j ∈ S, bet a j (i.insertNth 0 y) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [bet,bet,forecast_prefix a i j (h j hj).le]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (h j hj).ne
  simp

theorem step (a : Coeff (n+1)) (i : Fin (n+1)) (S : Finset (Fin (n+1)))
    (h : ∀ j ∈ S, j < i) (y : V n) :
    (∫ t, sectionAt (wealth a (insert i S)) i t y) ≤
      ∫ t, sectionAt (wealth a S) i t y := by
  let z := forecast a i (i.insertNth 0 y)
  let B := ∑ j ∈ S, bet a j (i.insertNth 0 y)
  let K := Real.exp B * cube n y
  have hk : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) ((cube_isLaw n).nonneg y)
  have he (t : ℝ) : sectionAt (wealth a S) i t y = line t * K := by
    simp only [sectionAt,wealth,previous_sum a i S h y t,cube_split,B,K]
    ring
  have hi : i ∉ S := fun hi => lt_irrefl _ (h i hi)
  have he' (t : ℝ) : sectionAt (wealth a (insert i S)) i t y =
      Real.exp (3*z*t) * line t * (Real.exp (-(3*z)^2/6)*K) := by
    rw [sectionAt,wealth,Finset.sum_insert hi,previous_sum a i S h,bet,Fin.insertNth_apply_same,
      forecast_prefix a i i le_rfl,cube_split]
    change Real.exp (3 * (t*z) - 3/2*z^2 + B) * _ = _
    rw [show 3*(t*z)-3/2*z^2+B = 3*z*t + (-(3*z)^2/6) + B by ring,Real.exp_add,Real.exp_add]
    unfold K
    ring
  simp_rw [he',he,integral_mul_const,line_mass,one_mul]
  refine (mul_le_mul_of_nonneg_right (Paths.line_mgf (3*z))
    (mul_nonneg (Real.exp_nonneg _) hk)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,show (3*z)^2/6 + -(3*z)^2/6 = 0 by ring,Real.exp_zero,one_mul]

theorem integrate_last {F : Density (n+1)} (hi : Integrable F) (i : Fin (n+1)) :
    (∫ x, F x) = ∫ y, ∫ t, sectionAt F i t y := by
  rw [integrate_split hi i]
  exact integral_integral_swap ((split_integrable_iff _ i).mpr hi)

theorem wealth_le (a : Coeff n) (S : Finset (Fin n)) : (∫ x, wealth a S x) ≤ 1 := by
  induction S using Finset.induction_on_max with
  | empty => simpa only [wealth,Finset.sum_empty,Real.exp_zero,one_mul] using (cube_isLaw n).mass.le
  | insert i S h ih =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      refine le_trans ?_ ih
      rw [integrate_last (wealth_int a (insert i S)) i,integrate_last (wealth_int a S) i]
      exact integral_mono ((split_integrable_iff _ i).mpr (wealth_int a (insert i S))).integral_prod_right
        ((split_integrable_iff _ i).mpr (wealth_int a S)).integral_prod_right (step a i S h)

end Diagonal.Prediction
