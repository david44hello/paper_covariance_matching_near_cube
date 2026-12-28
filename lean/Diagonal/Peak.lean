-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Basic
public import Diagonal.StripCore
public import Diagonal.Hellinger

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal


namespace PeakProof

variable {n : ℕ} {f : Density n} {p k p₀ : ℝ}

theorem dist_bounds (hn : 2 ≤ n) (hf : IsLaw f) (hp : 0 < p) (hp' : p < 1) :
    0 ≤ deltaDist f p ∧ deltaDist f p ≤ 1 := by
  have := StripProof.idx_nonempty hn
  obtain ⟨⟨⟨i,j,s⟩, _⟩, ha⟩ := exists_eq_ciInf_of_finite
    (f := fun a : StripProof.Index n =>
      tv f (uniform (strip p a.val.1 a.val.2.1 a.val.2.2)))
  unfold deltaDist
  rw [← ha]
  exact ⟨tv_nonneg _ _, tv_le_one hf (StripProof.strip_body hp hp' i j s).isLaw⟩

theorem model_bound (hn : 2 ≤ n) (hf : IsLaw f) (hp : 0 < p) (hp' : p < 1)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    modelZ p + c * p * deltaDist f p ^ 2 ≤ 2 * p := by
  obtain ⟨hl,hu⟩ := dist_bounds hn hf hp hp'
  have hd : deltaDist f p ^ 2 ≤ 1 := by nlinarith
  have h := mul_le_of_le_one_right (show 0 ≤ c * p by positivity) hd
  linarith [StripProof.modelZ_le hp hp', mul_le_of_le_one_left hp.le hc']

/-- Absolute constants for the last absorption in the average and difference coordinates. -/
theorem absorption {A R z z₀ δ : ℝ} (hk : 1 ≤ k) (hp : 0 < p)
    (hsmall : 2 * k * p ≤ 1)
    (hobj : 3 * (A - R) ≤ p * (z - z₀))
    (htv : p ^ 2 * δ ^ 2 ≤ k * A)
    (hrough : R ≤ k * p ^ 3)
    (hspill : A ≤ 2 * k * p ^ 3 → R ≤ k * p * A ∨ 2 * R ≤ A) :
    z₀ + (1 / (2 * k)) * p * δ ^ 2 ≤ z := by
  have hk0 : 0 < k := by linarith
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_right
    (le_trans (by positivity : 0 ≤ p ^ 2 * δ ^ 2) htv) hk0
  have hr : 2 * R ≤ A := by
    rcases le_total A (2 * k * p ^ 3) with h | h
    · rcases hspill h with h' | h'
      · linarith [mul_le_mul_of_nonneg_right hsmall ha]
      · exact h'
    · linarith
  have h : A ≤ p * (z - z₀) := by linarith
  have h' := htv.trans (mul_le_mul_of_nonneg_left h hk0.le)
  have h'' : p * δ ^ 2 ≤ k * (z - z₀) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [h']
  field_simp
  nlinarith only [h'', mul_nonneg hp.le (sq_nonneg δ)]

/-- The stronger alternative for sufficiently small p follows from either
separation threshold. The TV bound has linear rather than square-root scale
for a centered density. -/
theorem separate {c t z r w : ℝ} (hp : 0 < p) (hc : 0 < c) (hc' : c ≤ 1)
    (hr : r ≤ 2 * p) (h : min (c * w) r ≤ z)
    (ht : t ^ 2 ≤ w) (hsep : (2 / c) * Real.sqrt p ≤ t) : r ≤ z := by
  have h1 := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 2 / c * Real.sqrt p).trans hsep)).mpr hsep
  rw [mul_pow, div_pow, Real.sq_sqrt hp.le] at h1
  have h2 : 2 * p ≤ c * w := by
    have h3 := h1.trans ht
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith only [h3, mul_le_of_le_one_left hp.le hc', hp]
  exact (le_min (hr.trans h2) le_rfl).trans h

theorem separate_centered {c z r t : ℝ} (hc : 0 < c) (hr : r ≤ 2 * p)
    (h : min (c * t) r ≤ z) (hsep : (2 / c) * p ≤ t) : r ≤ z := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hsep
  exact (le_min (hr.trans (by linarith)) le_rfl).trans h

/-- Global and small-volume estimates from the two regimes of pair correlation.
The last two conditions control the loss A in average-coordinate variance and
the gain R in difference-coordinate variance, measured in units of 2p. -/
theorem density_estimates (hk : 1 ≤ k) (hp₀ : 0 < p₀) (hp₀' : p₀ < 1)
    (hh : ∀ {n : ℕ} {f : Density n}, 2 ≤ n → IsLaw f → OnCube f → Pair f (9/10) →
      J f ≤ k * Z f)
    (hl : ∀ {n : ℕ} {f : Density n}, 2 ≤ n → IsLaw f → OnCube f → Pair f (9/10) →
      linearError f ≤ k * Z f)
    (hangle : ∀ {n : ℕ} {f : Density n} {p : ℝ}, 2 ≤ n → IsLaw f → OnCube f →
      ¬ Pair f (9/10) → 0 < p → p ≤ 1 → Peak f p → p ≤ k * Z f)
    (hloss : ∀ {n : ℕ} {f : Density n} {p : ℝ}, 2 ≤ n → IsLaw f → OnCube f →
      ¬ Pair f (9/10) → 0 < p → p ≤ p₀ → Peak f p → Z f ≤ 2 * p →
      ∃ A R : ℝ, 3 * (A - R) ≤ p * (Z f - modelZ p) ∧
      p ^ 2 * deltaDist f p ^ 2 ≤ k * A ∧ R ≤ k * p ^ 3 ∧
      (A ≤ 2 * k * p ^ 3 → R ≤ k * p * A ∨ 2 * R ≤ A)) :
    ∃ p₁ c C : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c ∧ 0 < C ∧ DensityEstimates p₁ c C := by
  have hk0 : 0 < k := by linarith
  let c := 1 / (2 * k)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hkc : 2 * k * c = 1 := by unfold c; field_simp
  refine ⟨min p₀ c, c, 2/c, lt_min hp₀ hc, lt_of_le_of_lt (min_le_left _ _) hp₀',
    hc, by positivity, ?_⟩
  intro n hn f p hf ho hp hp' hpk
  have hj : 0 ≤ J f := integral_nonneg fun _ => sq_nonneg _
  have hu := J_le_two hf (cube_isLaw n)
  have ht := tv_nonneg f (cube n)
  have ht' := tv_le_one hf (cube_isLaw n)
  have hsep : Pair f (9/10) → c * J f ≤ Z f ∧
      (Centered f → c * tv f (cube n) ≤ Z f) := by
    intro hpair
    have h1 := hh hn hf ho hpair
    constructor
    · apply (mul_le_mul_iff_right₀ (show 0 < 2*k by positivity)).mp
      rw [← mul_assoc, hkc]
      linarith
    · intro hcent
      have h2 := hl hn hf ho hpair
      rw [centered_linearError hcent] at h2
      apply (mul_le_mul_iff_right₀ (show 0 < 2*k by positivity)).mp
      rw [← mul_assoc, hkc]
      linarith
  have hglobal : c * p * J f ≤ Z f ∧ (Centered f → c * p * tv f (cube n) ≤ Z f) := by
    by_cases hpair : Pair f (9/10)
    · have hcp : c * p ≤ c := mul_le_of_le_one_right hc.le hp'
      exact ⟨(mul_le_mul_of_nonneg_right hcp hj).trans (hsep hpair).1,
        fun he => (mul_le_mul_of_nonneg_right hcp ht).trans ((hsep hpair).2 he)⟩
    · have ha := hangle hn hf ho hpair hp hp' hpk
      have aux : c * p * 2 ≤ Z f := by
        apply (mul_le_mul_iff_right₀ hk0).mp
        calc
          _ = 2 * k * c * p := by ring
          _ ≤ k * Z f := by rw [hkc, one_mul]; exact ha
      exact ⟨(mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c*p)).trans aux,
        fun _ => (mul_le_mul_of_nonneg_left (by linarith : tv f (cube n) ≤ 2)
          (by positivity : 0 ≤ c*p)).trans aux⟩
  refine ⟨hglobal.1, hglobal.2, ?_⟩
  intro hsmall
  have h₀ := hsmall.trans (min_le_left _ _)
  have hr := model_bound hn hf hp (h₀.trans_lt hp₀') hc hc'
  let r := modelZ p + c * p * deltaDist f p ^ 2
  have hm : min (c * J f) r ≤ Z f ∧ (Centered f → min (c * tv f (cube n)) r ≤ Z f) := by
    by_cases hpair : Pair f (9/10)
    · exact ⟨min_le_of_left_le (hsep hpair).1, fun he => min_le_of_left_le ((hsep hpair).2 he)⟩
    have hr' : r ≤ Z f := by
      rcases le_total (2*p) (Z f) with hz | hz
      · exact hr.trans hz
      obtain ⟨A,R,hobj,hd,hb,hspill⟩ := hloss hn hf ho hpair hp h₀ hpk hz
      exact absorption hk hp ((mul_le_mul_of_nonneg_left
        (hsmall.trans (min_le_right _ _)) (by positivity : 0 ≤ 2*k)).trans_eq hkc)
        hobj hd hb hspill
    exact ⟨min_le_of_right_le hr', fun _ => min_le_of_right_le hr'⟩
  exact ⟨hm.1, hm.2, separate hp hc hc' hr hm.1 (tv_sq_le_J hf (cube_isLaw n)),
    fun he => separate_centered hc hr (hm.2 he)⟩

end PeakProof
end Diagonal
