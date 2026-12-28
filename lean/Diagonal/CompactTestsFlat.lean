-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsDensity
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

namespace FromPaths

variable {n : ℕ} {f : Density (n+2)} {i : Fin (n+2)} {j : Fin (n+1)}
    {F : ℝ → ℝ → ℝ} {B ρ : ℝ}

theorem slice_mean (a : Slice) (h : OneDim.Law a.p) : a.mean = ∫ x, x * a.p x := by
  have he := integral_add_compl (s := Ioo a.l a.r) measurableSet_Ioo h.int
  rw [a.mass,h.mass] at he
  have hz : (∫ x in (Ioo a.l a.r)ᶜ, a.p x) = 0 := by linarith
  have h0 := (integral_eq_zero_iff_of_nonneg h.nn h.int.integrableOn).mp hz
  rw [Slice.mean,← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (Ioo a.l a.r)ᶜ, a.p x = 0 at h0
  rw [ae_restrict_iff' measurableSet_Ioo.compl] at h0
  filter_upwards [h0] with x hx
  by_cases hx' : x ∈ Ioo a.l a.r
  · exact indicator_of_mem hx' _
  rw [indicator_of_notMem hx' _,show a.p x = 0 from hx hx',mul_zero]

theorem FlatBox.slices (p : FlatBox f i j F) (hf : IsLaw f) (ho : OnCube f) :
    ∃ a : ℝ → Slice, ∀ x, |x| ≤ 3/4 → (a x).p = marginal (Affinity.cond f i x) j := by
  have h (x : ℝ) (hx : |x| ≤ 3/4) :
      ∃ a : Slice, a.p = marginal (Affinity.cond f i x) j := by
    have hh := p.pos x hx
    obtain ⟨h1,h2⟩ := cond_law hf ho i x hh
    apply slice_of_law (OneDim.marginal_law_cube h1 h2 j)
    · intro y
      apply le_of_mul_le_mul_left _ hh
      rw [fact hh]
      exact p.upper _ hx _
    intro y hy
    apply le_of_mul_le_mul_left _ hh
    rw [fact hh]
    exact p.lower _ hx _ hy
  choose g hg using h
  exact ⟨fun x => if hx : |x| ≤ 3/4 then g x hx else g 0 (by norm_num),
    fun x hx => by simp only [dite_eq_left hx]; exact hg x hx⟩

theorem FlatBox.projection (p : FlatBox f i j F) (hf : IsLaw f) (ho : OnCube f) :
    ∃ q : Projection f i (i.succAbove j) F,
      ∀ t, |t| ≤ 3/4 → (q.slice t).mean = mean (Affinity.cond f i t) j := by
  obtain ⟨a,ha⟩ := p.slices hf ho
  have h0 : |(0:ℝ)| ≤ 3/4 := by norm_num
  have hw (x : ℝ) (hx : |x| ≤ 3/4) : OneDim.Law (a x).p := by
    rw [ha x hx]
    obtain ⟨hl,hc⟩ := cond_law hf ho i x (p.pos x hx)
    exact OneDim.marginal_law_cube hl hc j
  have hp (x : ℝ) (hx : |x| ≤ 3/4) (y : ℝ) :
      marginal f i x * (a x).p y = pair f i j x y := by
    rw [ha _ hx,fact (p.pos _ hx)]
  have hm (x : ℝ) (hx : x ∈ band) (u : ℝ) (hu : u ∈ Ioo (a x).l (a x).r)
      (v : ℝ) (hv : v ∈ Ioo (a (-x)).l (a (-x)).r) :
      (marginal f i x * (a x).p u) * (marginal f i (-x) * (a (-x)).p v) ≤
        (marginal f i 0 * (a 0).p ((u+v)/2))^2 := by
    have h1 : |x| ≤ 3/4 := abs_le.mpr ⟨by linarith [hx.1],hx.2.le⟩
    have h2 : |-x| ≤ 3/4 := by rwa [abs_neg]
    have h3 : 0 < pair f i j x u := (hp x h1 u) ▸ mul_pos (p.pos _ h1) ((a x).pos _ hu)
    have h4 : 0 < pair f i j (-x) v :=
      (hp _ h2 v) ▸ mul_pos (p.pos _ h2) ((a (-x)).pos _ hv)
    have he := pair_chord hf ho (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h3 h4
    rw [show 1/2*x+1/2*(-x) = 0 by ring,show 1/2*u+1/2*v = (u+v)/2 by ring] at he
    rw [hp _ h1,hp _ h2,hp _ h0,← Real.log_le_log_iff
      (mul_pos h3 h4) (pow_pos he.1 2),Real.log_mul h3.ne' h4.ne',Real.log_pow]
    norm_num
    linarith only [he.2]
  have hr := restrict_pair (F := F) (i := i) (j := j) hf ho
    (fun x hx y hy => (p.box _ (mid_outer hx) _ (mid_outer hy)).1)
  have hfactor (x) (hx : |x| ≤ 3/4) (y) (hy : |y| ≤ 13/16) :
      marginal f i x * (a x).p y = density F x y :=
    (hp _ hx _).trans (p.box _ (in_box.mpr (by linarith)) _ (in_box.mpr (by linarith))).1
  refine ⟨⟨p.patch hf ho,hr,a,(hw 0 h0).nn,(hw 0 h0).mass,hfactor,hm⟩,?_⟩
  intro x hx
  obtain ⟨hl,hc⟩ := cond_law hf ho i x (p.pos x hx)
  change (a x).mean = _
  rw [slice_mean _ (hw _ hx), ha _ hx, OneDim.marginal_mean hl hc]

/-- Fixed-box version of Lemma 2.2 for the actual iterated marginals.
In dimension one the pair condition is empty. -/
def BoxFlatness (B ρ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+2)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∃ F : Fin (m+2) → Fin (m+2) → ℝ → ℝ → ℝ,
      ∀ i (j : Fin (m+1)), F (i.succAbove j) i = (fun x y => F i (i.succAbove j) y x) ∧
        FlatBox f i j (F i (i.succAbove j))

theorem flat_pairs (h : BoxFlatness B ρ) : FlatPairs B ρ := by
  obtain ⟨δ,hδ,hh⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro m
  cases m with
  | zero =>
    intro f _ _ _ _
    exact ⟨fun _ _ _ _ => 0,fun _ j => Fin.elim0 j⟩
  | succ m =>
    intro f hf ho hp hz
    obtain ⟨F,hF⟩ := hh f hf ho hp hz
    exact ⟨F, fun i j => ⟨(hF i j).1,(hF i j).2.projection hf ho⟩⟩

end FromPaths
end Diagonal.CompactTests

