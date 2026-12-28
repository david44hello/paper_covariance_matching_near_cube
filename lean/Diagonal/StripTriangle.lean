-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripBox
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

def width (a b : ℝ) := a + b - 2 * a * b

def orient (s : Bool) (x : ℝ) := if s then x else -x

def corner (a b : ℝ) (s : Bool) (φ : ℝ → ℝ) (t u : ℝ) :=
  if width a b < b * t + a * orient s u then φ t else 0

variable {a b : ℝ}

lemma corner_slice (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ unitI) :
    (∫ u in unitI, corner a b true φ t u) =
      (Icc (1 - 2*a) 1).indicator (fun x => b/a * ((x - (1 - 2*a)) * φ x)) t := by
  let z := (width a b - b * t) / a
  have he : ∀ u, corner a b true φ t u = (Ioi z).indicator (fun _ => φ t) u := by
    intro u
    have h : width a b < b * t + a * u ↔ z < u := by
      dsimp [z]
      rw [div_lt_iff₀ ha]
      constructor <;> intro h <;> nlinarith
    simp only [corner, orient, ite_true, h, Set.indicator, mem_Ioi]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hz : -1 ≤ z := by
    rw [le_div_iff₀ ha]
    unfold width
    nlinarith [ht.2]
  rw [show Ioi z ∩ unitI = Ioc z 1 by
        ext x
        simp only [mem_inter_iff, mem_Ioi, unitI, mem_Icc, mem_Ioc]
        grind,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]
  by_cases ht' : 1 - 2*a ≤ t
  · rw [indicator_of_mem (show t ∈ Icc (1-2*a) 1 from ⟨ht',ht.2⟩),
      max_eq_left (sub_nonneg.mpr (show z ≤ 1 by
        rw [div_le_iff₀ ha]; unfold width; nlinarith))]
    dsimp [z, width]
    field_simp
    ring
  · rw [indicator_of_notMem (show t ∉ Icc (1-2*a) 1 from fun h => ht' h.1),
      max_eq_right (sub_nonpos.mpr (show 1 ≤ z by
        rw [le_div_iff₀ ha]; unfold width; nlinarith)), zero_mul]

theorem corner_formula (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (s : Bool) (φ : ℝ → ℝ) :
    (∫ t in unitI, ∫ u in unitI, corner a b s φ t u) =
    b/a * ∫ t in (1-2*a)..(1:ℝ), (t - (1-2*a)) * φ t := by
  have hs : Icc (1-2*a) 1 ⊆ unitI := Icc_subset_Icc (by linarith) le_rfl
  calc
    _ = ∫ t in unitI, (Icc (1-2*a) 1).indicator
        (fun x => b/a * ((x - (1-2*a)) * φ x)) t := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [← corner_slice ha hb hb' φ ht]
      cases s
      · exact unitI_neg (corner a b true φ t)
      · rfl
    _ = _ := by
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hs,
        integral_const_mul, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

theorem triangle_mass (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (s : Bool) :
    (∫ t in unitI, ∫ u in unitI, corner a b s (fun _ => 1) t u) = 2*a*b := by
  rw [corner_formula ha ha' hb hb']
  simp only [mul_one]
  rw [intervalIntegral.integral_sub (by exact continuous_id.intervalIntegrable _ _)
        (by exact continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem triangle_sq (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (s : Bool) :
    (∫ t in unitI, ∫ u in unitI, corner a b s (fun t => t^2) t u) =
      2*a*b * (1 - 4*a/3 + 2*a^2/3) := by
  rw [corner_formula ha ha' hb hb']
  simp_rw [show ∀ t : ℝ, (t - (1-2*a)) * t^2 = t^3 - (1-2*a) * t^2 by intro t; ring]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num
  field_simp
  ring

end StripProof
end Diagonal
