-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitFactor
public import Diagonal.FlatLimitScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ} {P : LawOn n} {i : Fin n} {B ρ : ℝ} {D : ℕ → Block n}

abbrev Lin (n : ℕ) := V n →ₗ[ℝ] ℝ

def axis (i : Fin n) : Lin n := LinearMap.proj i
@[simp] lemma axis_apply (i : Fin n) (x : V n) : axis i x = x i := rfl
lemma lin_cont (L : Lin n) : Continuous L := L.continuous_of_finiteDimensional

def toPlane (L : Lin n) (i : Fin n) : V n →ₗ[ℝ] Plane := L.prod (axis i)
def planeLaw (P : LawOn n) (L : Lin n) (i : Fin n) : Prob :=
  P.map (toPlane L i)

lemma plane_eval (L : Lin n) (i : Fin n) {g : Plane → ℝ} (hg : Continuous g) :
    (∫ z, g z ∂M (planeLaw P L i)) = ∫ x, g (L x,x i) ∂μ P := by
  rw [planeLaw,Parallel.M,ProbabilityMeasure.toMeasure_map,integral_map
    (toPlane L i).continuous_of_finiteDimensional.measurable.aemeasurable hg.aestronglyMeasurable]
  rfl

lemma split_view (hw : Weak D P) (hu : Interval P i) (L : Lin n)
    (hm : (∫ x, L x ∂μ P) = 0) (hc : (∫ x, L x*x i ∂μ P) = 0) :
    Split (planeLaw P L i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g hg _ _
    rw [plane_eval L i (g := fun y => g y.2) (hg.comp continuous_snd)]
    exact hu g hg
  · rw [planeLaw,Parallel.M,ProbabilityMeasure.toMeasure_map,integrable_map_measure
      continuous_fst.aestronglyMeasurable
      (toPlane L i).continuous_of_finiteDimensional.measurable.aemeasurable]
    exact hw.supp.int (lin_cont L)
  · rw [plane_eval L i continuous_fst]; exact hm
  · rw [plane_eval L i (g := fun y => y.1*y.2) (by fun_prop)]; exact hc
  let d (m : ℕ) : View := ⟨n,(D m).f,(D m).law,(D m).off,toPlane L i⟩
  refine ⟨d,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro g
  change Tendsto (fun m => ∫ z, g z ∂M (d m).prob) atTop
    (𝓝 (∫ z, g z ∂M (planeLaw P L i)))
  rw [plane_eval L i g.continuous]
  exact (hw.tests (g.continuous.comp (toPlane L i).continuous_of_finiteDimensional)).congr'
    (.of_forall fun m => ((d m).eval g.continuous.measurable).symm)

/-- Conditional mean zero and exponential factorization for any centered,
orthogonal linear combination of the selected coordinates. -/
lemma regression (hw : Weak D P) (hu : Interval P i) (L : Lin n)
    (hm : (∫ x, L x ∂μ P) = 0) (hc : (∫ x, L x*x i ∂μ P) = 0)
    {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ x, q (x i)*L x ∂μ P) = 0 ∧
      (∫ x, Real.exp (L x)*q (x i) ∂μ P) =
      (∫ x, Real.exp (L x) ∂μ P) * (∫ x, q (x i) ∂μ P) := by
  have hs := split_view hw hu L hm hc
  constructor
  · have h := hs.orthogonal 1 hq
    simp only [one_mul] at h
    rw [plane_eval L i (g := fun z => q z.2*z.1)
      ((hq.comp continuous_snd).mul continuous_fst)] at h
    exact h
  obtain ⟨C,hC⟩ := (Q_body n).1.exists_bound_of_continuousOn (lin_cont L).continuousOn
  have ht := hs.taper_product (-1) (-C) hq
  rw [plane_eval L i (g := fun z => taper (-1) (-C) z.1 * q z.2)
      (((taper_cont _ _).comp continuous_fst).mul (hq.comp continuous_snd)),
    plane_eval L i (g := fun z => taper (-1) (-C) z.1)
      ((taper_cont _ _).comp continuous_fst),← hu _ hq] at ht
  have he (f : V n → ℝ) : (∫ x, taper (-1) (-C) (L x)*f x ∂μ P) =
      Real.exp (-C) * ∫ x, Real.exp (L x)*f x ∂μ P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw.supp] with x hx
    have h := hC x hx
    rw [Real.norm_eq_abs] at h
    rw [taper,min_eq_right (by linarith [le_abs_self (L x)] :
      -C - -1*L x ≤ 0),show -C - -1*L x = -C + L x by ring,Real.exp_add,mul_assoc]
  have h1 := he (fun _ => 1)
  simp only [mul_one] at h1
  change (∫ x, taper (-1) (-C) (L x)*q (x i) ∂μ P) =
    (∫ x, taper (-1) (-C) (L x) ∂μ P) * _ at ht
  rw [he (fun x => q (x i)),h1,mul_assoc] at ht
  exact mul_left_cancel₀ (Real.exp_pos _).ne' ht

end Diagonal.FlatLimit
