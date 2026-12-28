-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripBand
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

variable {n : ℕ} {a b p : ℝ}

theorem free_second {i j k : Fin (n+1)} (hki : k ≠ i) (hkj : k ≠ j)
    (s : Bool) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    (∫ x in band i j s a b, x k ^ 2) = volume.real (band i j s a b) / 3 := by
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hkj.symm
  let B := band (k.succAbove i) (k.succAbove j) s a b
  let A := band i j s a b
  have hc : IsCompact B := (band_symm _ _ s ha ha' hb hb').1.1
  have hx (φ : ℝ → ℝ) (hφ : Continuous φ) :
      (∫ x in B, φ (x k)) = volume.real A * ∫ t in unitI, φ t := by
    let F := B.indicator (fun x => φ (x k))
    have hf : IntegrableOn F (Q (n+1)) := by
      exact (integrable_indicator_iff hc.measurableSet |>.mpr
        ((hφ.comp (continuous_apply k)).continuousOn.integrableOn_compact hc)).integrableOn
    have eq : ∀ t ∈ unitI, ∀ y : V n,
        F (k.insertNth t y) = A.indicator (fun _ => φ t) y := by
      intro t ht y
      have he : k.insertNth t y ∈ B ↔ y ∈ A := by
        have ht' : |t| ≤ 1 := abs_le.mpr ht
        simp only [B, A, band, Q, mem_inter_iff, mem_ofPred_eq, k.forall_iff_succAbove,
          k.insertNth_apply_same, k.insertNth_apply_succAbove, ht', true_and]
      by_cases hy : y ∈ A
      · simp [F, hy, he.mpr hy]
      · simp [F, hy, mt he.mp hy]
    have hsub : B ⊆ Q (n+1) := inter_subset_left
    rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator hc.measurableSet,
      box_split hf k, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp_rw [eq t ht]
    rw [setIntegral_indicator (band_symm i j s ha ha' hb hb').1.1.measurableSet,
      inter_eq_self_of_subset_right (show A ⊆ Q n from inter_subset_left), setIntegral_const,
      smul_eq_mul]
  have hm := hx (fun _ => 1) continuous_const
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    unitI, Real.volume_real_Icc] at hm
  norm_num at hm
  change (∫ x in B, x k ^ 2) = volume.real B / 3
  rw [hx (fun t => t ^ 2) (by fun_prop), unitI_sq, hm]
  ring

theorem band_axis {i j : Fin (n+2)} (hij : i ≠ j) (s : Bool)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    (1-a*b) * (1 - 3 * cov (uniform (band i j s a b)) i i) =
      2*a*b*(1-a)^2 := by
  rw [symm_cov (band_symm i j s ha ha' hb hb'), band_second hij s ha ha' hb hb',
    band_volume hij s ha ha' hb hb']
  have h : 0 < 1 - a*b := by nlinarith
  field_simp
  ring

theorem band_Z {i j : Fin (n+2)} (hij : i ≠ j) (s : Bool)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    (1-a*b) * Z (uniform (band i j s a b)) =
      2*a*b*((1-a)^2 + (1-b)^2) := by
  let B := band i j s a b
  have hs := band_symm i j s ha ha' hb hb'
  have hd : ∀ k, (1-a*b) * (1 - 3 * cov (uniform B) k k) =
      (if k = i then 2*a*b*(1-a)^2 else 0) + (if k = j then 2*a*b*(1-b)^2 else 0) := by
    intro k
    by_cases hi : k = i
    · subst k
      simp [hij, B, band_axis hij s ha ha' hb hb']
    by_cases hj : k = j
    · subst k
      simp only [hi, ite_false, ite_true, zero_add, B, band_swap i j s a b]
      rw [mul_comm a b, band_axis hij.symm s hb hb' ha ha']
      ring
    simp only [hi, hj, ite_false, zero_add, B, symm_cov hs, free_second hi hj s ha ha' hb hb']
    have hv := body_vol_pos hs.1
    field_simp
    ring
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => hd k)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at H
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change (1-a*b) * ((↑(n+2 : ℕ) : ℝ) - 3 * (∑ k, cov (uniform B) k k)) = _
  rw [H]
  ring

lemma band_is_strip (i j : Fin n) (s : Bool) (ha : 0 < a) (he : a = 1-radius p) :
    band i j s a a = strip p i j s := by
  ext x
  simp only [band, strip, orient, mem_inter_iff, mem_ofPred_eq, ← mul_add, abs_mul, abs_of_pos ha]
  rw [show width a a = a * (2 * radius p) by unfold width; rw [he]; ring,
    mul_le_mul_iff_right₀ ha]

/-- §9, including the unrestricted coordinates and both choices of sign. -/
theorem model (hp : 0 < p) (hp' : p < 1) {i j : Fin n} (hij : i ≠ j) (s : Bool) :
    volume.real (strip p i j s) = p * 2 ^ n ∧ Z (uniform (strip p i j s)) = modelZ p := by
  obtain ⟨hr,hr',he⟩ := radius_facts hp hp'
  have ha : 0 < 1-radius p := by linarith
  have ha' : 1-radius p < 1 := by linarith
  have hm : 1 - (1-radius p)*(1-radius p) = p := by nlinarith
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => exact (hij (Subsingleton.elim _ _)).elim
  | n + 2 =>
    rw [← band_is_strip i j s ha rfl, band_volume hij s ha ha' ha ha', hm]
    refine ⟨rfl, ?_⟩
    have hz := band_Z hij s ha ha' ha ha'
    rw [hm] at hz
    rw [modelZ, eq_div_iff hp.ne', mul_comm, hz]
    ring

end StripProof
end Diagonal
