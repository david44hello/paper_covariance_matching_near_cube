-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Basic
public import Diagonal.StripModel
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

theorem overlap {n : ℕ} {K D : Set (V n)} {v : ℝ} (hk : Body K) (hd : Body D)
    (hv : volume.real K = v) (hv' : volume.real D = v) :
    v * tv (uniform K) (uniform D) = v - volume.real (D ∩ K) := by
  have hv0 : 0 < v := hv ▸ hk.volume_pos
  have he : ∀ x, min (uniform K x) (uniform D x) = (D ∩ K).indicator (fun _ => v⁻¹) x := by
    intro x
    by_cases hx : x ∈ K <;> by_cases hy : x ∈ D <;>
      simp [uniform, hx, hy, hv, hv', hv0.le]
  rw [tv_overlap hk.isLaw hd.isLaw]
  simp_rw [he]
  rw [integral_indicator_const _ (hd.1.measurableSet.inter hk.1.measurableSet), smul_eq_mul]
  field_simp

variable {r t : ℝ}

def edge (r t x : ℝ) := Icc (x + 2*r - t/8) (x + 2*r)
def window (r t : ℝ) (s : Bool) : Set (V 2) :=
  {x | x 0 ∈ Icc (1/4 : ℝ) (1/2) ∧ -orient s (x 1) ∈ edge r t (x 0)}

lemma edge_subset (hr : 0 < r) (hr' : r ≤ 1/16) (ht : t ≤ r/8) {x : ℝ}
    (hx : x ∈ Icc (1/4 : ℝ) (1/2)) : edge r t x ⊆ unitI := by
  exact Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])


lemma window_box (hr : 0 < r) (hr' : r ≤ 1/16) (ht : t ≤ r/8) (s : Bool) :
    window r t s ⊆ Q 2 := by
  intro x h i
  have h1 := abs_le.mpr (edge_subset hr hr' ht h.1 h.2)
  fin_cases i
  · change |x 0| ≤ 1
    exact abs_le.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  · cases s <;> simpa [orient] using h1

lemma window_volume (hr : 0 < r) (hr' : r ≤ 1/16) (ht : 0 < t) (ht' : t ≤ r/8)
    (s : Bool) : volume.real (window r t s) = t / 32 := by
  let A := Icc (1/4 : ℝ) (1/2)
  let F := fun x y : ℝ => {v | x ∈ A ∧ -orient s v ∈ edge r t x}.indicator (fun _ => (1:ℝ)) y
  have hc : Continuous (fun x : V 2 => -orient s (x 1)) := by
    cases s <;> simp [orient] <;> fun_prop
  have hm : MeasurableSet (window r t s) := by
    change MeasurableSet ((fun x : V 2 => x 0) ⁻¹' A ∩
      ({x | x 0 + 2*r - t/8 ≤ -orient s (x 1)} ∩ {x | -orient s (x 1) ≤ x 0 + 2*r}))
    apply MeasurableSet.inter (measurableSet_Icc.preimage (measurable_pi_apply 0))
    exact (measurableSet_le (by fun_prop) hc.measurable).inter
       (measurableSet_le hc.measurable (by fun_prop))
  have he : (fun x : V 2 => F (x 0) (x 1)) = (window r t s).indicator (fun _ => (1:ℝ)) := by
    ext x
    unfold F window A
    by_cases h : x 0 ∈ Icc (1/4 : ℝ) (1/2) ∧ -orient s (x 1) ∈ edge r t (x 0)
    · rw [indicator_of_mem, indicator_of_mem] <;> exact h
    · rw [indicator_of_notMem, indicator_of_notMem] <;> exact h

  have hu (x : ℝ) : Measurable (F x) := by
    have ho : Measurable (fun v => -orient s v) := by
      cases s <;> simp [orient] <;> fun_prop
    exact measurable_const.indicator ((MeasurableSet.const _).inter
      (measurableSet_Icc.preimage ho))
  have hf : IntegrableOn (fun x : V 2 => F (x 0) (x 1)) (Q 2) := by
    rw [he]
    exact (integrableOn_const (box_compact 2).measure_lt_top.ne).indicator hm
  have H (x : ℝ) : (∫ y in unitI, F x y) = A.indicator (fun _ => t/8) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hh : (∫ y in unitI, (edge r t x).indicator (fun _ => (1:ℝ)) y) = t/8 := by
        rw [setIntegral_indicator (show MeasurableSet (edge r t x) from measurableSet_Icc),
          inter_eq_self_of_subset_right (edge_subset hr hr' ht' hx),
          setIntegral_const, smul_eq_mul, mul_one, edge, Real.volume_real_Icc_of_le (by linarith)]
        ring
      cases s
      · simpa [F, hx, orient] using hh
      · rw [← hh, ← unitI_neg ((edge r t x).indicator (fun _ => (1:ℝ)))]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
        by_cases hy : -y ∈ edge r t x
        · simp [F, hx, orient, hy]
        · simp [F, hx, orient, hy]
    · simp [F, hx]
  calc
    _ = ∫ x in Q 2, F (x 0) (x 1) := by
      rw [he, setIntegral_indicator hm,
        inter_eq_self_of_subset_right (window_box hr hr' ht' s), setIntegral_const,
        smul_eq_mul, mul_one]
    _ = _ := by
      rw [box_two (n := 0) 0 1 (by decide) F hu hf]
      simp_rw [H]
      have hs : A ⊆ unitI := Icc_subset_Icc (by norm_num) (by norm_num)
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hs,
        setIntegral_const, smul_eq_mul, pow_zero, one_mul]
      norm_num [A, Real.volume_real_Icc]
      ring

end StripProof
end Diagonal
