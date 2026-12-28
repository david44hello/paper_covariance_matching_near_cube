-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Affinity
public import Diagonal.OneDim
public import Diagonal.CompactTestsCovariance
public import Diagonal.CompactTestsMatch
public import Diagonal.CompactTestsBridge
public import Diagonal.CompactTestsFlat
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

/-! Section 5. A single choice of test in all dimensions. The
two path inputs concern the preceding sections, before the midpoint
quantile calculation, the rectangle estimate or covariance recovery. -/

variable {B κ H ρ : ℝ} {h : ℝ → ℝ}

/-- The prior inputs are used at the specified pair cutoff. -/
theorem rectangles (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B ρ) (ht : TestPaths B ρ h) :
    Rectangles B ρ h :=
  rectangles_of_cov t hs hk hb hm hp (covariances t ht)

theorem estimate (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B ρ) (ht : TestPaths B ρ h) :
    Estimate B ρ h :=
  estimate_of_rectangles t hs hk hb hm (rectangles t hs hk hb hm hp ht)

theorem Estimate.norms (est : Estimate B ρ h) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {n : ℕ} (f : Density n),
      IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      Real.sqrt (∑ i, (Affinity.average f h i - mean f i)^2) +
      Real.sqrt (∑ i, ∑ j, (raw f h i j - raw (cube n) h i j)^2) ≤ C * z B f := by
  obtain ⟨d,C,hd,hC,he⟩ := est
  refine ⟨d,2*C,hd,by positivity,?_⟩
  intro n f hf ho hpair hz
  obtain ⟨hx,hy⟩ := he f hf ho hpair hz
  have hn := mul_nonneg hC.le (z_nonneg hs hk hb hf ho)
  have h1 := Real.sqrt_le_sqrt (sumsq_le (v := fun i => Affinity.average f h i - mean f i) hx)
  have h2 := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_sq hn] at h1 h2
  linarith only [h1,h2]

/-- Lemma 5.1. Both Euclidean norms are written with scalar sums, including
the diagonal in the Frobenius norm. All constants precede the dimension. -/
theorem lemma_5_1 (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B ρ) (ht : TestPaths B ρ h) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {n : ℕ} (f : Density n),
      IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      Real.sqrt (∑ i, (Affinity.average f h i - mean f i)^2) +
      Real.sqrt (∑ i, ∑ j, (raw f h i j - raw (cube n) h i j)^2) ≤ C * z B f :=
  (estimate t hs hk hb hm hp ht).norms hs hk hb

/-- The §5 input for Affinity, with the same h as the other two theorems. -/
theorem affinity (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B (1/2)) (ht : TestPaths B (1/2) h) :
    RectangleInputs B h :=
  rectangles t hs hk hb hm hp ht

/-- The part of Earlier.tests beyond the rectangles is Lemma 5.2. -/
theorem affinity_tests (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B (1/2)) (ht : TestPaths B (1/2) h)
    (fit : Fits B h) :
    ∃ (u : ℝ → ℝ) (K : ℝ), BoundedTest u K ∧
      Eval (fun x => u x * line x) 0 ∧ Eval (fun x => u x * x * line x) (1/3) ∧
      RectangleInputs B u ∧ Fits B u :=
  ⟨h,H,t.toBoundedTest,t.zero,t.normalized,affinity t hs hk hb hm hp ht,fit⟩

/-- One test and compatible constants for the three applications. -/
theorem shared (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B (1/2)) (ht : TestPaths B (1/2) h) :
    RectangleInputs B h ∧
      ∃ K : ℝ, 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K h ∧
        ∀ C : ℝ, 192 + 72*K + 36*(1+H)*K ≤ C → Match.TestBound C := by
  have hr := affinity t hs hk hb hm hp ht
  obtain ⟨K,c⟩ := control t hs hk hb hm hr
  exact ⟨hr,K,c.one,c.scalar,c.linear t,fun _ hC => c.match_bound t hC⟩

/-- One choice independent of the input constants and the dimension. -/
def fixed := Classical.choose exists_test
def size := Classical.choose (Classical.choose_spec exists_test)

theorem fixed_test : Test fixed size :=
  Classical.choose_spec (Classical.choose_spec exists_test)

theorem fixed_linear (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B (1/2)) (ht : TestPaths B (1/2) fixed) :
    ∃ (K : ℝ) (h : ℝ → ℝ), 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K h :=
  linear_tests fixed_test hs hk hb hm (affinity fixed_test hs hk hb hm hp ht)

theorem fixed_match (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hp : Paths B (1/2)) (ht : TestPaths B (1/2) fixed) :
    ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → Match.TestBound C := by
  obtain ⟨_,K,hK,_,_,hmatch⟩ := shared fixed_test hs hk hb hm hp ht
  exact ⟨_,by nlinarith [fixed_test.pos],hmatch⟩


namespace FromPaths

/-- Lemma 5.1 directly from the §4 path interface and §2 projections. -/
theorem lemma_5_1 {P : ℝ} (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B ρ h) (hp : FlatPairs B ρ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {n : ℕ} (f : Density n),
      IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      Real.sqrt (∑ i, (Affinity.average f h i - mean f i)^2) +
      Real.sqrt (∑ i, ∑ j, (raw f h i j - raw (cube n) h i j)^2) ≤ C * z B f :=
  (estimate_of_rectangles t hs hk hb hm (rectangles t hs hk hb hm hc ht hp)).norms hs hk hb

/-- All three applications directly at the correlation threshold 1/2. -/
theorem shared {P : ℝ} (t : Test h H) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) h) (hp : FlatPairs B (1/2)) :
    RectangleInputs B h ∧
      ∃ K : ℝ, 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K h ∧
        ∀ C : ℝ, 192 + 72*K + 36*(1+H)*K ≤ C → Match.TestBound C := by
  have hr : RectangleInputs B h := rectangles t hs hk hb hm hc ht hp
  obtain ⟨K,c⟩ := control t hs hk hb hm hr
  exact ⟨hr,K,c.one,c.scalar,c.linear t,fun _ hC => c.match_bound t hC⟩


variable {P : ℝ}

/-- Specialization using the proved scalar estimates. The same h
can supply both the §4 estimates and all applications of Lemma 5.1. -/
theorem fixed_estimate (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B ρ fixed) (hp : FlatPairs B ρ) : Estimate B ρ fixed :=
  estimate_of_rectangles fixed_test OneDim.scalar one_pos hb (OneDim.marginalExpansion hb)
    (rectangles fixed_test OneDim.scalar one_pos hb (OneDim.marginalExpansion hb) hc ht hp)

theorem fixed_rectangles (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) fixed) (hp : FlatPairs B (1/2)) :
    RectangleInputs B fixed :=
  rectangles fixed_test OneDim.scalar one_pos hb (OneDim.marginalExpansion hb) hc ht hp

theorem fixed_linear (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) fixed) (hp : FlatPairs B (1/2)) :
    ∃ (K : ℝ) (h : ℝ → ℝ), 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K h :=
  linear_tests fixed_test OneDim.scalar one_pos hb (OneDim.marginalExpansion hb)
    (fixed_rectangles hb hc ht hp)

theorem fixed_match (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) fixed) (hp : FlatPairs B (1/2)) :
    ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → Match.TestBound C := by
  obtain ⟨_,K,hK,_,_,hm⟩ :=
    shared fixed_test OneDim.scalar one_pos hb (OneDim.marginalExpansion hb) hc ht hp
  exact ⟨_,by nlinarith [fixed_test.pos],hm⟩

theorem fixed_tests (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) fixed) (hp : FlatPairs B (1/2)) (hf : Fits B fixed) :
    ∃ (u : ℝ → ℝ) (K : ℝ), BoundedTest u K ∧
      Eval (fun x => u x * line x) 0 ∧ Eval (fun x => u x * x * line x) (1/3) ∧
      RectangleInputs B u ∧ Fits B u :=
  ⟨fixed,size,fixed_test.toBoundedTest,fixed_test.zero,fixed_test.normalized,
    fixed_rectangles hb hc ht hp,hf⟩

/-- The other correlation cutoffs are used only by the §4 profile theorem.
No further assumptions on the compact test are made there. -/
theorem earlier (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) fixed) (hp : FlatPairs B (1/2)) (hf : Fits B fixed)
    (hpr : ∀ r : ℝ, 0 < r → r < 1 → FlatProjections B r)
    (hpl : Diagonal.Paths.Prekopa)
    (hl : ∀ r : ℝ, 0 < r → r < 1 → Diagonal.Paths.LocalInputs B r) :
    Earlier B 1 :=
  ⟨hb,one_pos,le_rfl,OneDim.scalar,OneDim.marginalExpansion hb,hpr,
    Diagonal.Paths.section_moments hc hpl hl,fixed_tests hb hc ht hp hf⟩


/-- Lemma 5.1 for the fixed test using the explicit bounds on iterated
marginals and the §3–4 interfaces. -/
theorem fixed_lemma_5_1 (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B ρ fixed) (hp : BoxFlatness B ρ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {n : ℕ} (f : Density n),
      IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      Real.sqrt (∑ i, (Affinity.average f fixed i - mean f i)^2) +
      Real.sqrt (∑ i, ∑ j, (raw f fixed i j - raw (cube n) fixed i j)^2) ≤ C * z B f :=
  (fixed_estimate hb hc ht (flat_pairs hp)).norms OneDim.scalar one_pos hb

/-- The three test interfaces from the very same earlier data at 1/2. -/
theorem fixed_shared (hb : 4 ≤ B) (hc : Diagonal.Paths.PathInputs P)
    (ht : WithTest B (1/2) fixed) (hp : BoxFlatness B (1/2)) :
    RectangleInputs B fixed ∧
      ∃ K : ℝ, 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K fixed ∧
        ∀ C : ℝ, 192 + 72*K + 36*(1+size)*K ≤ C → Match.TestBound C :=
  shared fixed_test OneDim.scalar one_pos hb (OneDim.marginalExpansion hb) hc ht (flat_pairs hp)

end FromPaths

end Diagonal.CompactTests

