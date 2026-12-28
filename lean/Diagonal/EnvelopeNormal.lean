-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeGaussian
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {k : ℕ}

private def osc (t x : V k) : ℂ :=
  Complex.exp ((↑(t ⬝ᵥ x) : ℂ) * Complex.I)

private theorem normal_fourier (t : V k) :
    ∫ x, osc t x ∂normalVec k = Complex.exp (-(↑(t ⬝ᵥ t) : ℂ) / 2) := by
  let f := fun (i : Fin k) (x : ℝ) => Complex.exp (t i * (x : ℂ) * Complex.I)
  have hf (i : Fin k) : (∫ x, f i x ∂gaussianReal 0 1) =
      Complex.exp (-((t i : ℂ) * t i) / 2) := by
    unfold f
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp [pow_two, neg_div]
  calc
    _ = ∫ x, ∏ i, f i (x i) ∂normalVec k := by
      simp only [osc, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul, Complex.exp_sum, f]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod f]
      simp_rw [hf, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
      simp [dotProduct]

private theorem osc_ext {μ ν : Measure (V k)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t, (∫ x, osc t x ∂μ) = ∫ x, osc t x ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  let t : V k := fun i => L (Pi.single i 1)
  have ht (x : V k) : L x = t ⬝ᵥ x := by
    calc
      _ = L (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : Pi.single i (x i) = x i • (Pi.single i (1 : ℝ) : V k) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [hi, map_smul, smul_eq_mul, mul_comm]
  simp only [charFunDual_apply, ht]
  exact h t

private theorem osc_map (A : Sq k) (t : V k) :
    (∫ x, osc t x ∂(normalVec k).map A.mulVec) =
    Complex.exp (-(↑(t ⬝ᵥ (A * Aᵀ) *ᵥ t) : ℂ) / 2) := by
  have hm : Continuous (osc t) := by unfold osc dotProduct; fun_prop
  rw [integral_map (mulVec_cont A).measurable.aemeasurable hm.aestronglyMeasurable]
  have he (g : V k) : osc t (A *ᵥ g) = osc (t ᵥ* A) g := by rw [osc, dotProduct_mulVec]; rfl
  simp_rw [he]
  rw [normal_fourier, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- Orthogonal invariance on ordinary coordinate functions. -/
theorem normal_rotate (A : Sq k) (hA : A * Aᵀ = 1) :
    (normalVec k).map A.mulVec = normalVec k := by
  apply osc_ext
  intro t
  rw [osc_map, normal_fourier, hA, one_mulVec]

/-- When the symmetric part is scalar, the skew part has the same effect
in distribution as an independent noise. -/
theorem normal_skew (c : ℝ) (W : Skew k) :
    (normalVec k).map ((c • (1 : Sq k) + W.val).mulVec) =
    ((normalVec k).prod (normalVec k)).map
      (fun z => c • z.1 + W.val *ᵥ z.2) := by
  apply osc_ext
  intro t
  have hm : Continuous (osc t) := by unfold osc dotProduct; fun_prop
  have hg : Continuous (fun z : V k × V k => c • z.1 + W.val *ᵥ z.2) :=
    (continuous_fst.const_smul c).add ((mulVec_cont W.val).comp continuous_snd)
  have he (z : V k × V k) :
      osc t (c • z.1 + W.val *ᵥ z.2) = osc (c • t) z.1 * osc (t ᵥ* W.val) z.2 := by
    simp only [osc, dotProduct_add, dotProduct_mulVec, dotProduct_smul, smul_dotProduct,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  have hcov : (c • (1 : Sq k) + W.val) * (c • (1 : Sq k) + W.val)ᵀ =
      (c * c) • (1 : Sq k) + W.val * W.valᵀ := by
    rw [transpose_add, transpose_smul, transpose_one, W.property, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul, smul_neg]
    abel
  rw [osc_map, integral_map hg.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [he]
  rw [integral_prod_mul, normal_fourier, normal_fourier, ← Complex.exp_add, hcov,
    add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, smul_dotProduct,
    dotProduct_smul, smul_smul, Complex.ofReal_add]
  congr 1
  ring


/-- A standard Gaussian is the scaled difference of two independent copies. -/
theorem normal_difference (k : ℕ) :
    ((normalVec k).prod (normalVec k)).map
      (fun z => (Real.sqrt 2)⁻¹ • z.1 - (Real.sqrt 2)⁻¹ • z.2) = normalVec k := by
  let c := (Real.sqrt 2)⁻¹
  apply osc_ext
  intro t
  have hm : Continuous (osc t) := by unfold osc dotProduct; fun_prop
  have he (z : V k × V k) :
      osc t (c • z.1 - c • z.2) = osc (c • t) z.1 * osc ((-c) • t) z.2 := by
    simp only [osc, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, neg_mul,
      Complex.ofReal_neg, Complex.ofReal_sub, ← Complex.exp_add]
    congr 1
    ring
  have hg : Continuous (fun z : V k × V k => c • z.1 - c • z.2) := by fun_prop
  rw [integral_map hg.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [he]
  rw [integral_prod_mul, normal_fourier, normal_fourier, normal_fourier, ← Complex.exp_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_smul, smul_smul,
    neg_mul_neg, smul_eq_mul, show c * c = 1/2 by
      rw [← pow_two]; unfold c; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]]
  congr 1
  push_cast
  ring

end Envelope
end Diagonal

