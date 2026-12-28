-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftSource
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable {B ρ H K P A : ℝ} {h : ℝ → ℝ}

theorem source (hp : Poincare P) (hb : 4 ≤ B)
    (hH : 131072 ≤ H) (hf : IsLaw f) (ho : OnCube f) (hz : z B f ≤ 1)
    (he : ∀ i, Nonempty (Expansion (marginal f i) A (zi B f i)))
    (hd : ∀ i, A*zi B f i ≤ 1/1024)
    (hc : ContDiff ℝ 1 h) (hk : 0 ≤ K)
    (hl : ∀ x y, |h x - h y| ≤ K*|x-y|) (hh : P*K^2 ≤ H^2)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hsH : 8*s ≤ 1/(64*H^2))
    (hsmall : ∀ i, A*zi B f i ≤ s^2/1024)
    (hdom : ∀ i, ∀ᵐ t, |t| ≤ 1 → Dom2 (sectionAt f i t) ((1+s)/2)) :
    Nonempty (Source f A B H h) := by
  obtain ⟨hr,hsize,hop⟩ := natural_scale hf ho OneDim.scalar one_pos hb hz hH
  choose L hL using fun i => regular hf ho (he i).some (hd i)
  choose g hg using fun i => core_curvature hf ho (he i).some (hd i)
  refine ⟨⟨scaleR f,hr,hsize,hop,L,hL,g,hg,fun i => wide_convex hf ho (he i).some (hd i),
    ?_,concentration hp hf ho hr hop hc hk hl hh⟩⟩
  intro i t ht j W hw M hm hm'
  have hc' : t ∈ core (A*zi B f i) := show |t| < 1-64*(A*zi B f i) by linarith [hd i]
  have ht' : t ∈ wide (A*zi B f i) := show |t| < 1-8*(A*zi B f i) by linarith [hd i]
  have hint := interior_mono (marginal_wide (he i).some (hd i)) (wide_interior ht')
  have hu := interior_dom hf ho hint (by linarith) (hdom i)
  have hv := shift_small (he i).some ht (hd i) (hsmall i) hs
  refine (close_at hf ho (hL i t hc') hs hs' hu hv j W hw hm hm').trans ?_
  exact (mul_le_mul_of_nonneg_right hsH hm).trans_eq (by ring)

/-- All fields of the existing source record for an arbitrary smooth
normalized compact test, on the supplied flat-projection scale. -/
theorem section_data (hp : Poincare P) (hb : 4 ≤ B) (hf : FlatProjections B ρ)
    (ht : CompactTests.Test h K) :
    ∀ A L : ℝ, 0 < A → ∃ H δ : ℝ, 1024*A ≤ H ∧ L ≤ H ∧ 0 < δ ∧ SmoothTest h H ∧
      ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
        (∀ i, Nonempty (Expansion (marginal f i) A (zi B f i))) →
        (∀ i, A*zi B f i ≤ 1/1024) → Nonempty (Source f A B H h) := by
  intro A L hA
  obtain ⟨D,hD,hl,hsm⟩ := smooth_data ht
  let H := max (max (1024*A) L) (max 131072 (max (128*D) (Real.sqrt (P*D^2))))
  have h1 : max (1024*A) L ≤ H := le_max_left _ _
  have h2 : max 131072 (max (128*D) (Real.sqrt (P*D^2))) ≤ H := le_max_right _ _
  have h3 : max (128*D) (Real.sqrt (P*D^2)) ≤ H := (le_max_right _ _).trans h2
  have hH : 131072 ≤ H := (le_max_left _ _).trans h2
  have h0 : 0 < H := by linarith
  have hh : P*D^2 ≤ H^2 := (Real.sqrt_le_iff.mp ((le_max_right _ _).trans h3)).2
  let s := min (1/2) (1/(64*H^2)/8)
  have hs : 0 < s := by unfold s; positivity
  have hsH : 8*s ≤ 1/(64*H^2) :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 8)).mp (min_le_right _ _)
  obtain ⟨δ,hδ,hq⟩ := hf s hs
  refine ⟨H,min 1 (min δ (s^2/1024/A)),(le_max_left _ _).trans h1,
    (le_max_right _ _).trans h1,by positivity,hsm _ ((le_max_left _ _).trans h3),?_⟩
  intro m f hf ho hρ hz he hd
  have hz' := hz.trans (min_le_right _ _)
  have hq' := (hq f hf ho hρ (hz'.trans (min_le_left _ _))).2
  refine source hp hb hH hf ho (hz.trans (min_le_left _ _)) he hd
    (ht.smooth.of_le (by simp)) (zero_le_one.trans hD) hl hh hs
    (min_le_left _ _) hsH ?_ ?_
  · intro i
    exact (le_div_iff₀' hA).mp ((zi_bounds OneDim.scalar one_pos hb hf ho i).2.trans
      (hz'.trans (min_le_right _ _)))
  intro i
  filter_upwards [hq' i] with t h
  exact fun h' => (h h').2

theorem source_inputs (hp : Poincare P) (hb : 4 ≤ B) (hf : FlatProjections B ρ) :
    SourceInputs B ρ := by
  obtain ⟨h,K,ht⟩ := CompactTests.exists_test
  intro A hA
  obtain ⟨H,δ,h1,_,hδ,hh,h2⟩ := section_data hp hb hf ht A 0 hA
  exact ⟨H,δ,h,h1,hδ,hh,h2⟩

end Diagonal.Paths.Lifting
