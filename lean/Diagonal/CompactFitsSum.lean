-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsGlobal
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {s J M W : ℝ}

def OffBound (B W : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      rows (fun i j => cov f i j) ≤ W * z B f

theorem off_of_paths (hb : 4 ≤ B) (hc : PathInputs C) (hl : LocalInputs B (1/2)) :
    ∃ W : ℝ, 0 < W ∧ OffBound B W := by
  obtain ⟨t,W,T,ht,hW,_,hh⟩ := uniform_bounds hc hl
  refine ⟨W,hW,min t (1/8),by positivity,?_⟩
  intro n f hf ho hs
  have hp := pair_small hf ho OneDim.scalar one_pos hb (min_le_right _ _) hs
  exact (hh f hf ho hp (hs.1.trans (min_le_left _ _))).1

theorem diagonal (hb : 4 ≤ B) (hf : IsLaw f) (ho : OnCube f) (hz : z B f ≤ 1/4)
    (i : Fin (n+1)) : 1/6 ≤ cov f i i := by
  have hi := (zi_bounds OneDim.scalar one_pos hb hf ho i).2.trans hz
  unfold zi at hi
  nlinarith [sq_nonneg (mean f i)]

theorem slope_squares (hb : 4 ≤ B) (hf : IsLaw f) (ho : OnCube f) (hz : z B f ≤ 1/4)
    (hw : rows (fun i j => cov f i j) ≤ W * z B f)
    (hm : (∑ i, ∫ x, errorMass f id i x) ≤ M * z B f) :
    (∑ i, (N (tiltRow f id i)^2)^2) ≤ (72*(W+M)*z B f)^2 := by
  have hv := regression hf ho id_test (tiltRow f id) (fun i j => Or.inl rfl) hm
  have hd (i) : 1/6 ≤ mixed f id id i i := by
    rw [mixed_id hf ho]
    exact diagonal hb hf ho hz i
  have hu := slope_cost hf ho id_test id_test hv hd
  rw [show mixed f id id = fun i j => cov f i j from funext fun i => funext fun j =>
    mixed_id hf ho i j] at hu
  refine (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => sq_nonneg _)).trans
    (pow_le_pow_left₀ (by positivity) ?_ 2)
  simp only [N_sq]
  linarith only [hu,hw]

theorem both_sums (hb : 4 ≤ B) (hf : IsLaw f) (ho : OnCube f) (hz : z B f ≤ 1/4)
    (hw : rows (fun i j => cov f i j) ≤ W * z B f)
    (hm : 0 ≤ M) (ha : 0 < A) (hδ : δ ≤ 1) (hz' : z B f ≤ δ)
    (hu : ∀ i, (∫ x, errorMass f id i x) ≤ M * (δ * (8*A*zi B f i)) ∧
      (∫ x, errorMass f h i x) ≤ M * (δ * (8*A*zi B f i) + (N (tiltRow f id i)^2)^2)) :
    let L := M * (8*A + (72*(W+M*(8*A)))^2)
    (∑ i, ∫ x, errorMass f id i x) ≤ L * δ * z B f ∧
    (∑ i, ∫ x, errorMass f h i x) ≤ L * δ * z B f := by
  have hz0 := z_nonneg OneDim.scalar one_pos hb hf ho
  have h0 := hz0.trans hz'
  have h1 : (∑ i, ∫ x, errorMass f id i x) ≤ M * (δ*(8*A*z B f)) := by
    rw [z,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hu i).1
  have h2 : (∑ i, ∫ x, errorMass f id i x) ≤ M * (8*A) * z B f := by
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) hδ) hm)
  have hs := slope_squares hb hf ho hz hw h2
  let Q := 72*(W+M*(8*A))
  have h3 : (∑ i, (N (tiltRow f id i)^2)^2) ≤ Q^2 * (δ*z B f) := by
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hz' hz0) (sq_nonneg _))
  change _ ≤ M*(8*A+Q^2)*δ*z B f ∧ _ ≤ M*(8*A+Q^2)*δ*z B f
  constructor
  · linarith only [h1,mul_nonneg (mul_nonneg hm (sq_nonneg Q)) (mul_nonneg h0 hz0)]
  refine (Finset.sum_le_sum fun i _ => (hu i).2).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold z at *
  linarith only [mul_le_mul_of_nonneg_left h3 hm]

theorem fits_of_data (hb : 4 ≤ B) (hc : PathInputs C)
    (hl : LocalInputs B (1/2)) (hR : 1 ≤ R) (hK : 0 ≤ K) (hd : data B R K h)
    (hh : BoundedTest h J) (hH : 0 ≤ H) (ht : Taylor h H) : Fits B h := by
  obtain ⟨W,hW,t₁,ht₁,hoff⟩ := off_of_paths hb hc hl
  obtain ⟨t₂,ht₂,hdata⟩ := hd
  obtain ⟨A,t₃,hA,ht₃,hex⟩ := OneDim.marginalExpansion hb
  let M := rowCost H C R K
  have hm : 0 < M := rowCost_pos _ _ _ hK
  let L := M * (8*A + (72*(W+M*(8*A)))^2)
  have hL : 0 < L := by unfold L; positivity
  intro ε hε
  let δ := min 1 (ε/L)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have he : L*δ ≤ ε := (le_div_iff₀' hL).mp (min_le_right _ _)
  let s := min (min t₁ t₂) (min t₃ (min (δ^2/256) ((δ^2/256)^2/A)))
  have hs : 0 < s := by unfold s; positivity
  have h1 : s ≤ δ^2/256 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : s ≤ (δ^2/256)^2/A := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hs1 : s ≤ 1/4 := by nlinarith
  refine ⟨s,hs,?_⟩
  intro m f hf ho hu
  have hz := hu.1.trans hs1
  have hz' : z B f ≤ δ := hu.1.trans (by nlinarith)
  have ha := hoff f hf ho (hu.mono ((min_le_left _ _).trans (min_le_left _ _)))
  have hD := hdata f hf ho (hu.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have hr (i : Fin (m+1)) :
      (∫ x, errorMass f id i x) ≤ M * (δ * (8*A*zi B f i)) ∧
      (∫ x, errorMass f h i x) ≤ M * (δ * (8*A*zi B f i) + (N (tiltRow f id i)^2)^2) := by
    have hzi := (zi_bounds OneDim.scalar one_pos hb hf ho i).2.trans hu.1
    obtain ⟨E⟩ := hex f hf ho i (hzi.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsm := (le_div_iff₀' hA).mp (hzi.trans h2)
    obtain ⟨p⟩ := shape E hδ hδ' hs h1 hu.2.2 hsm
    refine mass_bound hc hf ho hR hK (hD i) p ?_ hh hH ht
    intro x hx
    have hlow := lower_everywhere hu.2.2 hs (by linarith) E x hx
    have ht0 : A*zi B f i ≤ 1/512 := by
      have hq := pow_le_one₀ hδ.le hδ' (n := 2)
      have hq' := pow_le_pow_left₀ (by positivity : 0 ≤ δ^2/256)
        (show δ^2/256 ≤ 1/256 by linarith) 2
      linarith
    exact ⟨by linarith,(expansion_bounds E ht0 (abs_lt.mpr hx)).2⟩
  obtain ⟨ha',hb'⟩ := both_sums hb hf ho hz ha hm.le hA hδ' hz' hr
  have hx := mul_le_mul_of_nonneg_right he (z_nonneg OneDim.scalar one_pos hb hf ho)
  refine ⟨⟨tiltRow f id,regression hf ho id_test _ (fun i j => Or.inl rfl)
    (ha'.trans hx)⟩,regression hf ho hh _ ?_ (hb'.trans hx)⟩
  intro i j
  right
  rw [testSlope,mixed_id hf ho,mixed_swap hf ho continuous_id hh.cont,
    div_mul_cancel₀ _ (show cov f i i ≠ 0 by linarith [diagonal hb hf ho hz i])]

end Diagonal.CompactFits

