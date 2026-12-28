-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

theorem cap_interpolation {q : ℝ → ℝ} {r b u : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hu : |u| ≤ b) (hi : IntegrableOn q (Icc (-(b+r)) (b+r)))
    (hmax : ∀ x ∈ Icc (-(b+r)) (b+r), q x ≤ 1)
    (hline : ∀ x y, x ≤ u → u ≤ y → min (q x) (q y) ≤ q u) :
    r * (1 - q u) ≤ (∫ v in Icc (-(b+r)) (-b), (1 - q v)) +
      (∫ v in Icc b (b+r), (1 - q v)) := by
  have hleft_sub : Icc (-(b+r)) (-b) ⊆ Icc (-(b+r)) (b+r) := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hright_sub : Icc b (b+r) ⊆ Icc (-(b+r)) (b+r) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hconst_int (a c d : ℝ) :
      IntegrableOn (fun _ : ℝ => d) (Icc a c) := by
    exact continuousOn_const.integrableOn_Icc
  have hleft_int :
      IntegrableOn (fun v => 1 - q v) (Icc (-(b+r)) (-b)) :=
    (hconst_int _ _ 1).sub (hi.mono_set hleft_sub)
  have hright_int :
      IntegrableOn (fun v => 1 - q v) (Icc b (b+r)) :=
    (hconst_int _ _ 1).sub (hi.mono_set hright_sub)
  have hleft_nonneg :
      0 ≤ ∫ v in Icc (-(b+r)) (-b), (1 - q v) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact sub_nonneg.mpr (hmax v (hleft_sub hv))
  have hright_nonneg :
      0 ≤ ∫ v in Icc b (b+r), (1 - q v) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact sub_nonneg.mpr (hmax v (hright_sub hv))
  have hvol_left : (volume (Icc (-(b+r)) (-b))).toReal = r := by
    rw [Real.volume_Icc, show -b - -(b+r) = r by ring,
      ENNReal.toReal_ofReal hr.le]
  have hvol_right : (volume (Icc b (b+r))).toReal = r := by
    rw [Real.volume_Icc, show b+r-b = r by ring,
      ENNReal.toReal_ofReal hr.le]
  have hconst_left :
      (∫ _ : ℝ in Icc (-(b+r)) (-b), (1 - q u)) = r * (1 - q u) := by
    rw [setIntegral_const]
    change (volume (Icc (-(b+r)) (-b))).toReal * (1 - q u) =
      r * (1 - q u)
    rw [hvol_left]
  have hconst_right :
      (∫ _ : ℝ in Icc b (b+r), (1 - q u)) = r * (1 - q u) := by
    rw [setIntegral_const]
    change (volume (Icc b (b+r))).toReal * (1 - q u) =
      r * (1 - q u)
    rw [hvol_right]
  by_cases hleft : ∀ x ∈ Icc (-(b+r)) (-b), q x ≤ q u
  · have hbound :
        (∫ _ : ℝ in Icc (-(b+r)) (-b), (1 - q u)) ≤
          ∫ v in Icc (-(b+r)) (-b), (1 - q v) := by
      apply integral_mono_ae (hconst_int _ _ (1 - q u)) hleft_int
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact sub_le_sub_left (hleft v hv) 1
    rw [hconst_left] at hbound
    linarith
  · push Not at hleft
    obtain ⟨x, hx, hxq⟩ := hleft
    have hright : ∀ y ∈ Icc b (b+r), q y ≤ q u := by
      intro y hy
      have hxy : min (q x) (q y) ≤ q u :=
        hline x y (le_trans hx.2 (abs_le.mp hu).1)
          (le_trans (abs_le.mp hu).2 hy.1)
      exact (min_le_iff.mp hxy).resolve_left (not_le_of_gt hxq)
    have hbound :
        (∫ _ : ℝ in Icc b (b+r), (1 - q u)) ≤
          ∫ v in Icc b (b+r), (1 - q v) := by
      apply integral_mono_ae (hconst_int _ _ (1 - q u)) hright_int
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact sub_le_sub_left (hright v hv) 1
    rw [hconst_right] at hbound
    linarith

end Diagonal
