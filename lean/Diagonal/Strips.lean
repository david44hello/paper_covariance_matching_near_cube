-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Diamond
public import Diagonal.Strip

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof

def ScalarVariance : Prop :=
  ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f → ∀ i, 3 * cov f i i ≤ 1

def AngleUpper (C : ℝ) : Prop :=
  ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f → ∀ i j, i ≠ j →
    9/10 ≤ gamma f i j → angle f i j ≤ C * Z f

def OrderedSections (κ K H δ : ℝ) : Prop :=
  ∀ {n : ℕ} {f : Density n} {p : ℝ}, 2 ≤ n → IsLaw f → OnCube f →
    0 < p → p ≤ δ → Peak f p → Z f ≤ 2*p → ∀ i j, i ≠ j →
    9/10 ≤ gamma f i j → ∃ q,
      SectionEstimates f p i j (reflected f i j) q (radius p) κ K H

theorem trace_nonnegative {n : ℕ} {f : Density n} (h : ∀ i, 3 * cov f i i ≤ 1) :
    0 ≤ Z f := by
  have he : (∑ k, (1 - 3 * cov f k k)) = Z f := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  rw [← he]
  exact Finset.sum_nonneg fun k _ => sub_nonneg.mpr (h k)

theorem peak_lower {n : ℕ} {f : Density n} {C p : ℝ}
    (hU : AngleUpper C) (hf : IsLaw f) (ho : OnCube f)
    (hd : ∀ i, 3 * cov f i i ≤ 1) (hpair : ¬ Pair f (9/10))
    (hp : 0 < p) (hp' : p ≤ 1) (hpk : Peak f p) :
    p ≤ Real.sqrt 8 * C * Z f := by
  obtain ⟨i,j,hij,hγ⟩ := pair_failure hf hpair
  have hs : deviation f i ≤ 1 := by
    have h := dev_sq hf i
    nlinarith [hd i]
  have h := (angle_lower hf ho hpk hp hp' hij hs).trans (hU hf ho i j hij hγ.le)
  rw [div_le_iff₀ (by positivity)] at h
  linarith only [h]

end PeakProof

open PeakProof in
/-- Theorem 1.2 from Theorems 1.3 and 1.4 at pair cutoff 9/10,
the scalar and angular estimates, and the indicated section estimates. -/
theorem theorem_1_2 {H L C κ K δ : ℝ}
    (hH : ∀ {n : ℕ} {f : Density n}, 2 ≤ n → IsLaw f → OnCube f → Pair f (9/10) →
      J f ≤ H * Z f)
    (hL : ∀ {n : ℕ} {f : Density n}, 2 ≤ n → IsLaw f → OnCube f → Pair f (9/10) →
      linearError f ≤ L * Z f)
    (hscalar : ScalarVariance) (hangle : AngleUpper C)
    (hκ : 0 < κ) (hK : 24 ≤ K) (hδ : 0 < δ)
    (hsections : OrderedSections κ K (2 * (8 * (1 + C ^ 2))) δ) :
    ∃ p₁ c M : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p₁ c M := by
  let k := max 300 (max H (max L
    (max (Real.sqrt 8 * C) (max (8 * (1 + C^2)) (81 * K^2 + 120)))))
  have hk : 300 ≤ k ∧ H ≤ k ∧ L ≤ k ∧ Real.sqrt 8 * C ≤ k ∧
      8 * (1 + C^2) ≤ k ∧ 81 * K^2 + 120 ≤ k := by
    have h : max 300 (max H (max L (max (Real.sqrt 8 * C)
      (max (8 * (1 + C^2)) (81 * K^2 + 120))))) ≤ k := le_rfl
    simpa only [max_le_iff] using h
  obtain ⟨h300,hh,hl,ha,hb,hs⟩ := hk
  let p₀ := min (1/2) (min δ (κ/108))
  have hp₀ : 0 < p₀ := by unfold p₀; positivity
  have hp₀' : p₀ ≤ 1/2 := min_le_left _ _
  apply density_estimates (k := k) (by linarith) hp₀ (by linarith)
  · intro n f hn hf ho h
    exact (hH hn hf ho h).trans (mul_le_mul_of_nonneg_right hh
      (trace_nonnegative (hscalar hf ho)))
  · intro n f hn hf ho h
    exact (hL hn hf ho h).trans (mul_le_mul_of_nonneg_right hl
      (trace_nonnegative (hscalar hf ho)))
  · intro n f p _ hf ho h hp hp' hpk
    exact (peak_lower hangle hf ho (hscalar hf ho) h hp hp' hpk).trans
      (mul_le_mul_of_nonneg_right ha (trace_nonnegative (hscalar hf ho)))
  · intro n f p hn hf ho hpair hp hp' hpk hz
    have hd := hscalar hf ho
    obtain ⟨i,j,hij,hγ⟩ := pair_failure hf hpair
    obtain ⟨hp2,hpδ,hpκ⟩ : p ≤ 1/2 ∧ p ≤ δ ∧ p ≤ κ/108 := by
      simpa only [p₀, le_min_iff] using hp'
    obtain ⟨q,hq⟩ := hsections hn hf ho hp hpδ hpk hz i j hij hγ.le
    obtain ⟨htv,hspill⟩ := section_control hn hf hij hp hp2 hκ hpκ hK hq
    have hR := rough_gain hf hd hij hp (by linarith) (hangle hf ho i j hij hγ.le) hz
    have hA : 0 ≤ loss f p i j (reflected f i j) := by
      linarith only [htv, show 0 ≤ p ^ 2 * deltaDist f p ^ 2 by positivity]
    refine ⟨_,_, objective hd hp (by linarith) hij (reflected f i j),
      htv.trans (mul_le_mul_of_nonneg_right h300 hA),
      hR.trans (mul_le_mul_of_nonneg_right hb (by positivity)), ?_⟩
    intro _
    rcases le_total (loss f p i j (reflected f i j)) (2*(8*(1+C^2))*p^3) with h | h
    · exact Or.inl ((hspill h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs hp.le) hA))
    · exact Or.inr (by linarith only [h,hR])

theorem DensityEstimates.peak_branch {p₀ c C : ℝ} (h : DensityEstimates p₀ c C)
    (hp₀ : p₀ < 1) : StripPeakBranch p₀ c C := by
  intro n hn f p hf ho hp hp' hpk
  exact ((h hn hf ho hp (hp'.trans hp₀.le) hpk).2.2 hp').2.2.1

theorem density_to_body
    (h : ∃ p₁ c M : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p₁ c M) :
    (∃ p₁ c₁ : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c₁ ∧ SmallVolumeStrips p₁ c₁) ∧
    StripSharpness := by
  obtain ⟨p₀,c,C,hp,hp',hc,hC,h⟩ := h
  exact theorem_1_1 hp hc hC (h.peak_branch hp')

end Diagonal
