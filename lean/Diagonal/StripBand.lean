-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripTriangle
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

variable {n : ℕ} {a b : ℝ}

/-- In an active coordinate square the omitted triangles have legs 2a and 2b. -/
def band (i j : Fin n) (s : Bool) (a b : ℝ) : Set (V n) :=
  Q n ∩ {x | |b * x i + a * orient s (x j)| ≤ width a b}

lemma band_symm (i j : Fin n) (s : Bool) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) : SymmetricBody (band i j s a b) := by
  have hw : 0 < width a b := by unfold width; nlinarith
  let ev (k : Fin n) : V n →ₗ[ℝ] ℝ := LinearMap.proj k
  cases s
  · simpa [ev, band, orient] using slab_body (b • ev i + a • (-ev j)) hw
  · simpa [ev, band, orient] using slab_body (b • ev i + a • ev j) hw

lemma band_swap (i j : Fin n) (s : Bool) (a b : ℝ) :
    band i j s a b = band j i s b a := by
  have he : width a b = width b a := by unfold width; ring
  ext x
  cases s
  · simp only [band, orient, Bool.false_eq_true, ite_false, mem_inter_iff, mem_ofPred_eq, he]
    rw [show b * x i + a * -x j = -(a * x j + b * -x i) by ring, abs_neg]
  · simp only [band, orient, ite_true, mem_inter_iff, mem_ofPred_eq, he]
    rw [add_comm (b*x i)]

lemma unit_reflect (f : Density n) :
    (∫ x in Q n, f (-x)) = ∫ x in Q n, f x := by
  have hh : ∀ x, (Q n).indicator (fun y => f (-y)) x = (Q n).indicator f (-x) := by
    intro x
    have hx : -x ∈ Q n ↔ x ∈ Q n := by simp [Q]
    by_cases h : x ∈ Q n
    · rw [indicator_of_mem h, indicator_of_mem (hx.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mp h)]
  rw [← integral_indicator (box_compact n).measurableSet,
    ← integral_indicator (f := f) (box_compact n).measurableSet]
  simp_rw [hh]
  exact integral_neg_eq_self _ _

lemma band_integral {i j : Fin (n+2)} (hij : i ≠ j) (s : Bool)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (φ : ℝ → ℝ) (hc : Continuous φ) (he : ∀ t, φ (-t) = φ t) :
    (∫ x in band i j s a b, φ (x i)) =
      2 ^ (n+1) * ((∫ t in unitI, φ t) - ∫ t in unitI, ∫ u in unitI, corner a b s φ t u) := by
  let g : Density (n+2) := fun x => φ (x i)
  let m : Density (n+2) := fun x => b*x i + a*orient s (x j)
  let F : Density (n+2) := fun x => corner a b s φ (x i) (x j)
  have hm : Continuous m := by cases s <;> simp [m, orient] <;> fun_prop
  have hg : IntegrableOn g (Q (n+2)) :=
    (hc.comp (continuous_apply i)).continuousOn.integrableOn_compact (box_compact _)
  have hmn : ∀ x, m (-x) = -m x := by
    intro x; cases s <;> simp [m, orient] <;> ring
  have hF : IntegrableOn F (Q (n+2)) := by
    have h : F = {x | width a b < m x}.indicator g := by
      ext x; simp [F, corner, m, g, Set.indicator]
    rw [h]
    exact hg.indicator (measurableSet_lt measurable_const hm.measurable)
  have hnF : IntegrableOn (fun x => F (-x)) (Q (n+2)) := by
    have h : (fun x => F (-x)) = {x | width a b < -m x}.indicator g := by
      ext x
      change (if width a b < m (-x) then φ ((-x) i) else 0) = _
      simp [hmn, he, Set.indicator, g]
    rw [h]
    exact hg.indicator (measurableSet_lt measurable_const hm.neg.measurable)
  have hdiff : ∀ x, {x | |m x| ≤ width a b}.indicator g x = g x - F x - F (-x) := by
    intro x
    change _ = g x - (if width a b < m x then g x else 0) -
      (if width a b < m (-x) then φ ((-x) i) else 0)
    have hw : 0 < width a b := by unfold width; nlinarith
    simp only [Set.indicator, mem_ofPred_eq, hmn, Pi.neg_apply, he, g, abs_le]
    split_ifs <;> grind
  have hcorner : (∫ x in Q (n+2), F x) =
      2 ^ n * ∫ t in unitI, ∫ u in unitI, corner a b s φ t u := by
    refine box_two i j hij (corner a b s φ) (fun t => ?_) hF
    unfold corner
    cases s <;> simp only [orient, Bool.false_eq_true, ite_true, ite_false] <;>
      apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) <;> exact measurable_const
  change (∫ x in Q (n+2) ∩ {x | |m x| ≤ width a b}, g x) = _
  rw [← setIntegral_indicator (measurableSet_le hm.abs.measurable measurable_const)]
  simp_rw [hdiff]
  have hsub : IntegrableOn (fun x => g x - F x) (Q (n+2)) := hg.sub hF
  rw [integral_sub hsub hnF, integral_sub hg hF, unit_reflect F, hcorner]
  dsimp [g]
  rw [box_one φ hc.measurable i]
  ring

lemma band_volume {i j : Fin (n+2)} (hij : i ≠ j) (s : Bool)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    volume.real (band i j s a b) = (1-a*b)*2^(n+2) := by
  have h := band_integral hij s ha ha' hb hb' (fun _ => 1) continuous_const (fun _ => rfl)
  rw [triangle_mass ha ha'.le hb hb'.le, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, unitI, Real.volume_real_Icc] at h
  rw [h]
  norm_num
  ring

lemma band_second {i j : Fin (n+2)} (hij : i ≠ j) (s : Bool)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    (∫ x in band i j s a b, x i ^ 2) = 2^(n+2) *
      (1/3 - a*b*(1-4*a/3+2*a^2/3)) := by
  rw [band_integral hij s ha ha' hb hb' (fun t => t^2) (by fun_prop) (fun t => neg_sq _),
    triangle_sq ha ha'.le hb hb'.le, unitI_sq]
  ring

end StripProof
end Diagonal
