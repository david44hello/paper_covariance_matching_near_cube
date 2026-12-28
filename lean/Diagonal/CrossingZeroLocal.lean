-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroPair
public import Diagonal.CapOrderScalar

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)
namespace Local

theorem choose_rows {A : Frame n} {ρ : ℝ} (hp : 0 < ρ) (hu : ρ ≤ 1) (ha : aligned A ρ) :
    ∃ I : Finset (Fin n), width A I ≤ 4*ρ ∧
      ρ * min 1 (Match.rows (mat A - 1)) ≤ width A I := by
  by_cases hs : width A Finset.univ ≤ 4*ρ
  · refine ⟨Finset.univ,hs,?_⟩
    have he : Match.rows (mat A-1) ≤ width A Finset.univ :=
      le_add_of_nonneg_right (total_nn _ _)
    exact (mul_le_of_le_one_left (le_min zero_le_one (Match.rows_nonneg _)) hu).trans
      ((min_le_right _ _).trans he)
  let g := fun i => (rowLen (mat A-1) i + rowLen (mat A.symm-1) i) / (2*ρ)
  have hg (i) (_ : i ∈ Finset.univ) : g i ≤ 1 := by
    unfold g
    exact (div_le_iff₀ (by positivity : 0 < 2*ρ)).mpr (by linarith [(ha i).1,(ha i).2.1])
  have he (s : Finset (Fin n)) : ∑ i ∈ s, g i = width A s / (2*ρ) := by
    simp only [g,← Finset.sum_div,Finset.sum_add_distrib,width,total]
  have hm : 1 ≤ ∑ i, g i := by
    rw [he,le_div_iff₀ (by positivity : 0 < 2*ρ)]
    linarith
  obtain ⟨I,_,hl,hh⟩ := CapOrder.select_weight Finset.univ g 1 hg hm zero_le_one
  rw [he,le_div_iff₀ (by positivity : 0 < 2*ρ)] at hl
  rw [he,div_le_iff₀ (by positivity : 0 < 2*ρ)] at hh
  exact ⟨I,by linarith,(mul_le_of_le_one_right hp.le (min_le_left _ _)).trans (by linarith)⟩

theorem absorb {A : Frame n} {r ρ : ℝ} (hr : 0 < r) (hh : Wide r)
    (hp : 0 < ρ) (hu : ρ ≤ 1/4) (hc : 10 * factor * ρ ≤ r) (ha : aligned A ρ) :
    min 1 (Match.rows (mat A-1)) ≤
      (2*factor / (ρ*r)) * tv (cube n) (reference A) := by
  obtain ⟨I,hI,hb⟩ := choose_rows hp (by linarith) ha
  have hw := width_nn A I
  have he := two_sides hr hh ha hp (by linarith) I (by linarith)
  have h1 : width A I ^ 2 + ρ * width A I ≤ 5 * ρ * width A I := by
    nlinarith only [mul_le_mul_of_nonneg_right hI hw]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < ρ*r)]
  linarith only [he,mul_le_mul_of_nonneg_left h1 factor_pos.le,
    mul_le_mul_of_nonneg_right hc hw,mul_le_mul_of_nonneg_left hb hr.le]

/-- Dimension-independent local variation estimate for every frame,
including those which are not covariance matched. -/
theorem exists_local_rows : ∃ c : ℝ, 0 < c ∧ CapOrder.LocalRows c := by
  obtain ⟨r,hr,hwide⟩ := CapOrder.small_ball (1/2) (by norm_num)
  have hf := factor_pos
  let ρ := min (1/4) (r/(10*factor))
  have hp : 0 < ρ := by unfold ρ; positivity
  have hu : ρ ≤ 1/4 := min_le_left _ _
  have hc : 10*factor*ρ ≤ r :=
    (le_div_iff₀' (by positivity : 0 < 10*factor)).mp (min_le_right _ _)
  obtain ⟨τ,hτ,h⟩ := align hp (by linarith)
  let c := max (1/τ) (2*factor / (ρ*r))
  refine ⟨c,by unfold c; positivity,?_⟩
  intro m _ A
  by_cases ht : tv (cube m) (reference A) ≤ τ
  · obtain ⟨B,hB,hb⟩ := h A ht
    refine ⟨B,hB,?_⟩
    have hh := absorb hr hwide hp hu hc (A:=B) hb
    rw [hB] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (tv_nonneg _ _))
  · refine ⟨A,rfl,(min_le_left _ _).trans ?_⟩
    have hl := mul_le_mul (show 1 / τ ≤ c from le_max_left _ _)
      (not_le.mp ht).le hτ.le (show 0 ≤ c by unfold c; positivity)
    rwa [div_mul_cancel₀ _ hτ.ne'] at hl

end Local
end Diagonal.Transition.Crossing
