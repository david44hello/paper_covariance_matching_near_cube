-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeOrient
public import Diagonal.CrossingNormal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open ProbabilityTheory Matrix
namespace Diagonal.Envelope
open scoped Matrix.Norms.Frobenius

namespace BlockLimit
open Transition.Crossing
variable {n k : ℕ} {b : ℝ}

/-- Ordinary coordinates on the cube and Euclidean coordinates in Lévy's theorem. -/
def osc (t x : V k) : ℂ := Complex.exp (↑(t ⬝ᵥ x) * Complex.I)

theorem osc_cont (t : V k) : Continuous (osc t) := by unfold osc dotProduct; fun_prop

def φ (P : ProbabilityMeasure (V k)) (t : V k) : ℂ :=
  ∫ x, osc t x ∂(P : Measure (V k))

theorem tendsto_iff {P : ℕ → ProbabilityMeasure (V k)} {Q : ProbabilityMeasure (V k)} :
    Tendsto P atTop (𝓝 Q) ↔ ∀ t, Tendsto (fun i => φ (P i) t) atTop (𝓝 (φ Q t)) := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm
  have he (R : ProbabilityMeasure (V k)) (t : V k) :
      charFun (R.map e : Measure (EuclideanSpace ℝ (Fin k))) (e t) = φ R t := by
    rw [ProbabilityMeasure.toMeasure_map, charFun_apply, integral_map
      e.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  constructor
  · intro h t
    simp_rw [← he]
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q h e.continuous) _
  intro h
  have ht : Tendsto (fun i => (P i).map e) atTop (𝓝 (Q.map e)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro y
    obtain ⟨t,rfl⟩ := e.surjective y
    simp_rw [he]
    exact h t
  have hi (R : ProbabilityMeasure (V k)) : (R.map e).map e.symm = R := by
    apply Subtype.ext
    simp only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      e.symm_comp_self, Measure.map_id]
  simpa only [hi] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht e.symm.continuous

def sample (M : Rect k n) (x : V n) : V k := Real.sqrt 3 • (M *ᵥ x)

@[fun_prop] theorem sample_cont (M : Rect k n) : Continuous (sample M) := by
  apply continuous_pi
  intro i
  simp only [sample, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  fun_prop

def law (M : Rect k n) : ProbabilityMeasure (V k) := (μ n).map (sample M)

theorem φ_law (M : Rect k n) (t : V k) :
    φ (law M) t = charFun (proj (t ᵥ* M) : Measure ℝ) (Real.sqrt 3) := by
  rw [φ, law, ProbabilityMeasure.toMeasure_map, integral_map
    (sample_cont M).measurable.aemeasurable (osc_cont t).aestronglyMeasurable,
    proj, ProbabilityMeasure.toMeasure_map, charFun_apply_real, integral_map
    (by apply Measurable.aemeasurable; unfold dotProduct; fun_prop) (by fun_prop)]
  simp only [osc, sample, dotProduct_smul, dotProduct_mulVec, smul_eq_mul, Complex.ofReal_mul]

abbrev normal (k : ℕ) := (normalVec k).toProbabilityMeasure

theorem φ_normal (t : V k) :
    φ (normal k) t = ↑(Real.exp (-(energy t) / 2)) := by
  let f := fun (i : Fin k) (x : ℝ) => Complex.exp (t i * (x : ℂ) * Complex.I)
  have hf (i : Fin k) : (∫ x, f i x ∂gaussianReal 0 1) =
      ↑(Real.exp (-(t i ^ 2) / 2)) := by
    unfold f
    rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
    simp [neg_div]
  calc
    _ = ∫ x, ∏ i, f i (x i) ∂normalVec k := by
      simp only [φ, normal, Measure.coe_toProbabilityMeasure, osc, dotProduct, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum, f]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod f]
      simp_rw [hf, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_div,
        Finset.sum_neg_distrib, energy]

/-- Pair the changing proportions with the random argument of the kernel.
This permits a single fixed bounded continuous test, including at zero weights. -/
theorem test_tendsto (hb : 0 ≤ b) {p : ℕ → V k} {q : V k}
    (hp : Tendsto p atTop (𝓝 q)) {P : ℕ → ProbabilityMeasure (V k)}
    {Q : ProbabilityMeasure (V k)} (hP : Tendsto P atTop (𝓝 Q)) (A : Sq k) :
    Tendsto (fun i => ∫ y, kernel16 b (p i) (A *ᵥ y) ∂(P i : Measure (V k))) atTop
      (𝓝 (∫ y, kernel16 b q (A *ᵥ y) ∂(Q : Measure (V k)))) := by
  let f := fun z : V k × V k => kernel16 b z.1 (A *ᵥ z.2)
  have hc : Continuous f := by
    have hm := mulVec_cont A
    unfold f kernel16
    fun_prop
  have hu (z) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _ _)]
    exact kernel_le_one hb _ _
  have he (r : V k) (R : ProbabilityMeasure (V k)) :
      (∫ z, f z ∂((diracProba r).prod R : Measure (V k × V k))) =
        ∫ y, kernel16 b r (A *ᵥ y) ∂(R : Measure (V k)) := by
    rw [ProbabilityMeasure.toMeasure_prod, diracProba, ProbabilityMeasure.coe_mk,
      Measure.dirac_prod, integral_map (by fun_prop) hc.aestronglyMeasurable]
  have hd : Tendsto (fun i => diracProba (p i)) atTop (𝓝 (diracProba q)) :=
    (continuous_diracProba.tendsto _).comp hp
  have ht : Tendsto (fun i => (diracProba (p i)).prod (P i)) atTop
      (𝓝 ((diracProba q).prod Q)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hd.prodMk_nhds hP)
  simp_rw [← he]
  exact ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le 1 hc hu ht

end BlockLimit
end Diagonal.Envelope

