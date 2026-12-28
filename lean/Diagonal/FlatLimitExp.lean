-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitOff
public import Diagonal.LinearCube

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ} {P : LawOn n} {B ρ : ℝ} {D : ℕ → Block n}

def form (u : V n) (S : Finset (Fin n)) : Lin n := ∑ i ∈ S, u i • axis i

lemma form_apply (u : V n) (S : Finset (Fin n)) (x : V n) :
    form u S x = ∑ i ∈ S, u i*x i := by simp [form,LinearMap.sum_apply]

lemma form_mean (h : Regime B ρ D) (hw : Weak D P) (u : V n) (S : Finset (Fin n)) :
    (∫ x, form u S x ∂μ P) = 0 := by
  simp_rw [form_apply]
  rw [integral_finsetSum _ (fun i _ => (hw.supp.int (continuous_apply i)).const_mul (u i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul,(interval_limit h hw i).m1,mul_zero]

lemma form_cross (h : Regime B ρ D) (hw : Weak D P) (u : V n)
    {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    (∫ x, form u S x * x i ∂μ P) = 0 := by
  simp_rw [form_apply,Finset.sum_mul,mul_assoc]
  have hi' (j : Fin n) : Integrable (fun x => u j*(x j*x i)) (μ P) := hw.supp.int (by fun_prop)
  rw [integral_finsetSum _ (fun j _ => hi' j)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul,show (∫ x, x j*x i ∂μ P) = 0 from
    off_limit h hw (fun h => hi (h ▸ hj)),mul_zero]

lemma product_exp (h : Regime B ρ D) (hw : Weak D P) (u : V n) (S : Finset (Fin n)) :
    (∫ x, Real.exp (form u S x) ∂μ P) = ∏ i ∈ S, ∫ t, Real.exp (u i*t)*line t := by
  induction S using Finset.induction_on with
  | empty => simp [form]
  | @insert i S hi ih =>
    have he (x : V n) : Real.exp (form u (insert i S) x) =
        Real.exp (form u S x) * Real.exp (u i*x i) := by
      rw [form_apply,Finset.sum_insert hi,add_comm,Real.exp_add,form_apply]
    simp_rw [he]
    rw [(regression hw (interval_limit h hw i) (form u S) (form_mean h hw _ _)
      (form_cross h hw u hi) (q := fun t => Real.exp (u i*t)) (by fun_prop)).2,ih,
      interval_limit h hw i (fun t => Real.exp (u i*t)) (by fun_prop),Finset.prod_insert hi,mul_comm]

def refLaw (n : ℕ) : Block n := ⟨cube n,cube_isLaw n,cube_off_Q⟩

lemma exp_eq (h : Regime B ρ D) (hw : Weak D P) (L : Lin n) :
    (∫ x, Real.exp (L x) ∂μ P) = ∫ x, Real.exp (L x) ∂μ (refLaw n).prob := by
  let u : V n := fun i => L (Pi.single i 1)
  have he (x : V n) : L x = form u Finset.univ x := by
    rw [form_apply]
    calc
      _ = L (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi : Pi.single i (x i) = x i • (Pi.single i (1:ℝ) : V n) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [hi,map_smul,smul_eq_mul,mul_comm]
  have hx : Linear.box = line := by
    ext x
    by_cases h : |x| ≤ 1
    · simp [Linear.box,line,h,abs_le.mp h]
    simp [Linear.box,line,h,indicator,← abs_le]
  simp_rw [he]
  rw [product_exp h hw,(refLaw n).eval]
  change _ = ∫ x, Real.exp (form u Finset.univ x)*cube n x
  simp_rw [form_apply,Real.exp_sum]
  rw [Linear.box_eq (fun i t => Real.exp (u i*t)),hx]

end Diagonal.FlatLimit
