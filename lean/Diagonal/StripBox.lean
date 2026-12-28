-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripCore
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
variable {n : ℕ}

abbrev unitI := Icc (-1 : ℝ) 1

theorem box_split {f : Density (n + 1)} (hf : IntegrableOn f (Q (n+1)))
    (i : Fin (n+1)) :
    (∫ x in Q (n+1), f x) =
      ∫ t in unitI, ∫ y in Q n, f (i.insertNth t y) := by
  let e : ℝ × V n ≃ᵐ V (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have hs : e ⁻¹' Q (n + 1) = unitI ×ˢ Q n := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Q, mem_ofPred_eq, Set.mem_prod, unitI, mem_Icc,
      i.forall_iff_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, abs_le]
  rw [← he.map_eq, setIntegral_map_equiv, hs, Measure.volume_eq_prod, setIntegral_prod]
  · rfl
  · rwa [← he.integrableOn_comp_preimage e.measurableEmbedding, hs, Measure.volume_eq_prod] at hf

theorem box_one (g : ℝ → ℝ) (hg : Measurable g) (i : Fin (n+1)) :
    (∫ x in Q (n+1), g (x i)) = 2 ^ n * ∫ t in unitI, g t := by
  change (∫ x in Q (n+1), g (Function.eval i x)) = _
  rw [box_eq, volume_pi, Measure.restrict_pi_pi, ← integral_map
    (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable, Measure.pi_map_eval,
    integral_smul_measure]
  simp [unitI, Real.volume_Icc, smul_eq_mul]
  norm_num

theorem box_two (i j : Fin (n+2)) (hij : i ≠ j) (f : ℝ → ℝ → ℝ)
    (hm : ∀ t, Measurable (f t))
    (hf : IntegrableOn (fun x : V (n+2) => f (x i) (x j)) (Q (n+2))) :
    (∫ x in Q (n+2), f (x i) (x j)) =
      2 ^ n * ∫ t in unitI, ∫ u in unitI, f t u := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  rw [box_split hf i, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  simp only [i.insertNth_apply_same, i.insertNth_apply_succAbove]
  exact box_one _ (hm t) k

theorem unitI_neg (g : ℝ → ℝ) :
    (∫ t in unitI, g (-t)) = ∫ t in unitI, g t := by
  simp only [unitI, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_neg, neg_neg]

theorem unitI_sq : (∫ t in unitI, t ^ 2) = (2:ℝ)/3 := by
  rw [unitI, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

/-- A symmetric uniform law has zero mean. No boundary convention is involved. -/
theorem symm_mean {K : Set (V n)} (hK : SymmetricBody K) : mean (uniform K) = 0 := by
  have hu : ∀ x, uniform K (-x) = uniform K x := by
    intro x
    by_cases hx : x ∈ K
    · rw [uniform, indicator_of_mem ((hK.2 x).mp hx), indicator_of_mem hx]
    · rw [uniform, indicator_of_notMem (mt (hK.2 x).mpr hx), indicator_of_notMem hx]
  ext i
  have he := integral_neg_eq_self (μ := (volume : Measure (V n)))
    (fun x => x i * uniform K x)
  simp only [hu, Pi.neg_apply, neg_mul, integral_neg] at he
  change (∫ x, x i * uniform K x) = 0
  linarith

theorem symm_cov {K : Set (V n)} (hK : SymmetricBody K) (i : Fin n) :
    cov (uniform K) i i = (∫ x in K, x i ^ 2) / volume.real K := by
  simp only [cov, Matrix.of_apply, symm_mean hK, sub_zero, ← sq]
  have hh : ∀ x, x i ^ 2 * uniform K x =
      K.indicator (fun y => y i ^ 2 * (volume.real K)⁻¹) x := by
    intro x
    by_cases hx : x ∈ K <;> simp [uniform, hx]
  simp_rw [hh]
  rw [integral_indicator hK.1.1.measurableSet, integral_mul_const, div_eq_mul_inv]

end StripProof
end Diagonal
