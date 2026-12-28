-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Basic
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.MarkovSlice

variable {n : ℕ}

private theorem cube_mass (m : ℕ) : (∫ x, cube m x) = 1 := (cube_isLaw m).mass
private theorem cube_integrable (m : ℕ) : Integrable (cube m) := (cube_isLaw m).integrable

private theorem cube_insert_le (i : Fin (n+1)) (t : ℝ) (y : V n) :
    cube (n+1) (i.insertNth t y) ≤ (1/2 : ℝ) * cube n y := by
  have h : i.insertNth t y ∈ Q (n+1) ↔ |t| ≤ 1 ∧ y ∈ Q n := by
    simp [Q, i.forall_iff_succAbove]
  by_cases hx : i.insertNth t y ∈ Q (n+1)
  · simp only [cube, uniform, indicator_of_mem hx, indicator_of_mem (h.mp hx).2,
      volume_Q, pow_succ, mul_inv_rev, one_div, le_refl]
  · have hz : cube (n+1) (i.insertNth t y) = 0 := by
      rw [cube, uniform, indicator_of_notMem hx]
    rw [hz]
    exact mul_nonneg (by norm_num) ((cube_isLaw n).nonneg y)

/-- A slab of half-width `r` in coordinate `i`, whose center depends
affinely on a different coordinate, has cube probability at most `r`. -/
theorem cube_slice_le {i j : Fin (n+1)} (hij : i ≠ j)
    {r : ℝ} (hr : 0 ≤ r) (a c : ℝ) :
    (∫ x in {x : V (n+1) | |x i - (a * x j + c)| ≤ r},
      cube (n+1) x) ≤ r := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let S : Set (V (n+1)) :=
    {x | |x i - (a * x (i.succAbove k) + c)| ≤ r}
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_le (by fun_prop) measurable_const
  let F : Density (n+1) := S.indicator (cube (n+1))
  have hF : Integrable F := (cube_integrable (n+1)).indicator hS
  have hsplit :
      Integrable (fun z : ℝ × V n => F (i.insertNth z.1 z.2))
        ((volume : Measure ℝ).prod volume) ↔ Integrable F :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _) (g := F)
  have hint := hsplit.mpr hF
  calc
    _ = ∫ x, F x := by
      unfold F
      rw [integral_indicator hS]
    _ = ∫ y : V n, ∫ t : ℝ, F (i.insertNth t y) := by
      rw [← (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.integral_comp' F]
      exact integral_prod_symm _ hint
    _ ≤ ∫ y : V n, r * cube n y := by
      apply integral_mono_ae hint.integral_prod_right ((cube_integrable n).const_mul r)
      filter_upwards [hint.prod_left_ae] with y hy
      let b := a * y k + c
      have hmem (t : ℝ) :
          i.insertNth t y ∈ S ↔ t ∈ Icc (b-r) (b+r) := by
        simp only [S, mem_ofPred_eq, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, abs_le, mem_Icc, b]
        constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]
      let M : ℝ → ℝ :=
        (Icc (b-r) (b+r)).indicator (fun _ => (1/2 : ℝ) * cube n y)
      have hM : Integrable M := by
        unfold M
        exact (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      have hle (t : ℝ) : F (i.insertNth t y) ≤ M t := by
        by_cases ht : t ∈ Icc (b-r) (b+r)
        · simpa only [F, M, indicator_of_mem ((hmem t).mpr ht),
            indicator_of_mem ht] using cube_insert_le i t y
        · simp only [F, M, indicator_of_notMem (mt (hmem t).mp ht),
            indicator_of_notMem ht, le_refl]
      calc
        (∫ t : ℝ, F (i.insertNth t y)) ≤ ∫ t, M t :=
          integral_mono hy hM hle
        _ = r * cube n y := by
          unfold M
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith only [hr])]
          ring
    _ = r := by rw [integral_const_mul, cube_mass, mul_one]

/-- The slicing estimate in Lemma 2.3. -/
theorem slice_le {f : Density (n+1)} {i j : Fin (n+1)} {p σ : ℝ}
    (hf : IsLaw f) (_hc : OnCube f) (hpeak : Peak f p)
    (hp : 0 < p) (_hp' : p ≤ 1) (hσ : 0 < σ) (_hσ' : σ ≤ 1)
    (hij : i ≠ j) (a c : ℝ) :
    (∫ x in {x : V (n+1) | |x i - (a * x j + c)| ≤ p * σ / 2},
      f x) ≤ σ / 2 := by
  let S : Set (V (n+1)) := {x | |x i - (a * x j + c)| ≤ p * σ / 2}
  change (∫ x in S, f x) ≤ σ / 2
  calc
    _ ≤ ∫ x in S, cube (n+1) x / p := by
      apply integral_mono_ae hf.integrable.integrableOn
        ((cube_integrable (n+1)).div_const p).integrableOn
      exact ae_restrict_of_ae hpeak
    _ ≤ σ / 2 := by
      rw [integral_div, div_le_iff₀ hp, show σ / 2 * p = p * σ / 2 by ring]
      exact cube_slice_le hij (r := p * σ / 2) (by positivity) a c

end Diagonal.MarkovSlice
