-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Escape
public import Diagonal.MatchAffine
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! The scaling statement immediately following Theorem 1.5.
We retain each individual frame throughout. -/

open LogConcaveEntropy278.Affine (mat transform)

theorem isotropic_conditions (hi : Isotropic f) : UnitVar f ∧ Pair f (1/2) := by
  have h (i j : Fin n) : 3 * cov f i j = (1 : Mat n) i j :=
    congrArg (fun A : Mat n => A i j) hi
  constructor
  · intro i
    have hh := h i i
    rw [Matrix.one_apply_eq] at hh
    linarith
  intro i j hij
  have hh := h i j
  rw [Matrix.one_apply_ne hij] at hh
  rw [show cov f i j = 0 by linarith, abs_zero]
  positivity

/-- Before passing to infima, with an absolute constant for all matched frames. -/
theorem matched_frames (h : Conclusion) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {f : Density n}, IsLaw f → Centered f →
      ∀ (A : Frame n), Matched f A →
      (∫ x in (A '' Q n)ᶜ, f x) ≤ tv f (reference A) ∧
      tv f (reference A) ≤ C * ∫ x in (A '' Q n)ᶜ, f x := by
  obtain ⟨_, _, hρ⟩ := h
  obtain ⟨C, _, hC, _, hh⟩ := hρ (1/2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n hn f hf hc A hm
  obtain ⟨hv, hp⟩ := isotropic_conditions (Match.isotropic_pull hf hm)
  have ht := hh hn (Match.map_law A.symm hf) (Match.map_centered A.symm hf hc) hv hp
  rw [Match.tv_pull, Match.escape_pull] at ht
  exact ⟨ht.1, ht.2.1⟩

/-- Covariance I and an arbitrary orthonormal frame scaled by √3.
The Gram equality specifies the scale without a choice of basis. -/
theorem scaled_frames (h : Conclusion) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {f : Density n}, IsLaw f → Centered f →
      cov f = 1 → ∀ A : Frame n, mat A * (mat A).transpose = (3 : ℝ) • (1 : Mat n) →
      (∫ x in (A '' Q n)ᶜ, f x) ≤ tv f (reference A) ∧
      tv f (reference A) ≤ C * ∫ x in (A '' Q n)ᶜ, f x := by
  obtain ⟨C, hC, ht⟩ := matched_frames h
  refine ⟨C, hC, ?_⟩
  intro n hn f hf hc hv A hA
  refine ht hn hf hc A ?_
  unfold Matched
  apply smul_right_injective (Mat n) (by norm_num : (3:ℝ) ≠ 0)
  change (3:ℝ) • cov (reference A) = (3:ℝ) • cov f
  rw [reference_cov, hv, hA]

end Escape
end Diagonal
