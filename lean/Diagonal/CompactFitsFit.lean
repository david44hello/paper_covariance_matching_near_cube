-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsSource
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {P s : ℝ}

theorem uniform_marginals (hb : 4 ≤ B) :
    ∃ s : ℝ, 0 < s ∧
      ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      ∀ i, ∀ x ∈ unit, 1/4 ≤ marginal f i x ∧ marginal f i x ≤ 1 := by
  obtain ⟨A,d,hA,hd,hE⟩ := OneDim.marginalExpansion hb
  let s := min (1/2) (min d ((1/512)/A))
  have hs : 0 < s := by unfold s; positivity
  have h1 : s ≤ 1/2 := min_le_left _ _
  have h2 : s ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : s ≤ (1/512)/A := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s,hs,?_⟩
  intro m f hf ho hu i x hx
  have hi := (zi_bounds OneDim.scalar one_pos hb hf ho i).2.trans hu.1
  obtain ⟨E⟩ := hE f hf ho i (hi.trans h2)
  have hl := lower_everywhere hu.2.2 hs (by linarith) E x hx
  exact ⟨by linarith,(expansion_bounds E ((le_div_iff₀' hA).mp (hi.trans h3)) (abs_lt.mpr hx)).2⟩

theorem uniform_op (hb : 4 ≤ B) (hc : PathInputs C) (hl : LocalInputs B (1/2)) :
    ∃ s : ℝ, 0 < s ∧
      ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f → Op f 2 := by
  obtain ⟨W,hW,t,ht,h⟩ := off_of_paths hb hc hl
  refine ⟨min 1 (min t (1/W)),by positivity,?_⟩
  intro m f hf ho hs
  have h1 := hs.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 := h f hf ho (hs.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := h2.trans ((le_div_iff₀' hW).mp h1)
  refine op_of_size hf ho OneDim.scalar one_pos hb (hs.1.trans (min_le_left _ _))
    (by norm_num) ?_
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_one] at h4
  linarith

theorem fixed_regular :
    ∃ K : ℝ, 1 ≤ K ∧ ContDiff ℝ 1 CompactTests.fixed ∧
      ∀ x y, |CompactTests.fixed x - CompactTests.fixed y| ≤ K * |x-y| := by
  obtain ⟨K,hK⟩ := CompactTests.FromPaths.smooth_test CompactTests.fixed_test
  have h := hK K le_rfl
  exact ⟨K,by linarith [h.size],CompactTests.fixed_test.smooth.of_le (by simp),h.lip⟩

theorem fixed_data (hb : 4 ≤ B) (hc : PathInputs C) (hl : LocalInputs B (1/2))
    (hP : 0 < P) (hs : Poincare P) :
    ∃ K : ℝ, 0 ≤ K ∧ data B (512^2) K CompactTests.fixed := by
  obtain ⟨u,hu,hf₁⟩ := uniform_marginals hb
  obtain ⟨v,hv,hf₂⟩ := uniform_op hb hc hl
  obtain ⟨K,hK,hh,hlip⟩ := fixed_regular
  refine ⟨5*(P*512^2*K^2)^2,by positivity,min u v,by positivity,?_⟩
  intro m f hf ho hf₀ i r hr hr'
  exact make_family hc hs hP hf ho (hf₁ f hf ho (hf₀.mono (min_le_left _ _)) i)
    (hf₂ f hf ho (hf₀.mono (min_le_right _ _))) hr hr' hh hK hlip

/-- The two §5.2 regressions. The identity slope is the difference of
the two central conditional means. For the compact test the output uses
the least-squares coefficient required by Affinity. -/
theorem fits (hb : 4 ≤ B) (hc : PathInputs C) (hl : LocalInputs B (1/2))
    (hP : 0 < P) (hs : Poincare P) :
    Fits B CompactTests.fixed := by
  obtain ⟨H,hH,ht⟩ := taylor_exists CompactTests.fixed_test.smooth
  obtain ⟨K,hK,hd⟩ := fixed_data hb hc hl hP hs
  exact fits_of_data hb hc hl (by norm_num) hK hd CompactTests.fixed_test.toBoundedTest
    (zero_le_one.trans hH) ht

theorem diffuse (hb : 4 ≤ B) (hc : PathInputs C)
    (ht : CompactTests.FromPaths.WithTest B (1/2) CompactTests.fixed)
    (hq : CompactTests.FromPaths.BoxFlatness B (1/2))
    (hP : 0 < P) (hs : Poincare P) : Diffuse B := by
  have t := CompactTests.fixed_test
  have hm := OneDim.marginalExpansion hb
  have hr := CompactTests.FromPaths.fixed_rectangles hb hc ht (CompactTests.FromPaths.flat_pairs hq)
  have hmeans := test_means OneDim.scalar one_pos hb hm t.toBoundedTest t.zero t.normalized
  have he := recover_matrix OneDim.scalar one_pos hb hmeans hr
  have hfit := fits hb hc (CompactTests.FromPaths.localInputs ht) hP hs
  exact diffuse_of_mean OneDim.scalar one_pos hb hm
    (mean_control OneDim.scalar one_pos hb t.toBoundedTest t.normalized he hfit)

end Diagonal.CompactFits

