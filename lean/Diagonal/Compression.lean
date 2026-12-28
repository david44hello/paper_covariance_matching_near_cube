-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompressionSpectral
public import Diagonal.CompressionRepresentatives
public import Diagonal.CompressionLimits
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Compression
open Envelope Matrix
open scoped Matrix.Norms.Frobenius
variable {n r k : ℕ} {ε : ℝ}

/-! §16, approximating a trace-bounded PSD sequence by blocks.
First pass to limiting block proportions. On the remaining nonempty
blocks choose a factor of norm at most one and pass to its limit. -/

theorem pick {α : ℕ → Type} (a : ∀ i, α i) {P : ∀ i, α i → Prop}
    (h : ∀ᶠ i in atTop, ∃ u, P i u) :
    ∃ f : ∀ i, α i, ∀ᶠ i in atTop, P i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ u, P i u then hi.choose else a i, ?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

variable {N : Dims} {D : Matrices}

/-- A convergent factor in fixed dimension yields the required limit
matrix. Multiplication by each block indicator matrix is isometric. -/
theorem fits_of_limit {B : ∀ i, Blocks (N i) k} {q : V k}
    {X : ∀ i, Factor (N i) r} {Y : ℕ → Factor k r} {Z : Factor k r}
    (he : 0 < ε) (hq : ∀ a, 0 < q a) (hsum : 1 - ε^2 ≤ ∑ a, q a)
    (hp : Proportions (N := N) B q)
    (hx : ∀ᶠ i in atTop, ‖X i‖ ≤ 1 ∧ ‖D (N i) - X i * (X i)ᵀ‖ ≤ ε)
    (hy : ∀ᶠ i in atTop, ‖mask (B i) (X i) - (B i).U * Y i‖ ≤ ε)
    (hz : ‖Z‖ ≤ 1) (hlim : Tendsto Y atTop (𝓝 Z)) :
    Fits (N := N) D B q (Z * Zᵀ) ε := by
  refine ⟨hp,hsum,fun δ hδ => ?_⟩
  filter_upwards [nonempty hp hq,hx,hy,Metric.tendsto_nhds.mp hlim (δ/2) (half_pos hδ)]
    with i hb hi hj hd
  rw [dist_eq_norm] at hd
  have h := norm_sub_le_norm_sub_add_norm_sub (mask (B i) (X i))
    ((B i).U * Y i) ((B i).U * Z)
  rw [← Matrix.mul_sub,iso hb] at h
  refine (residual hb hi.1 hz hi.2).trans ?_
  linarith only [he,h,hj,hd]

theorem compress_positive {B : ∀ i, Blocks (N i) k} {q : V k}
    {X : ∀ i, Factor (N i) r}
    (hN : Goes N) (he : 0 < ε) (hq : ∀ a, 0 < q a) (hsum : 1 - ε^2 ≤ ∑ a, q a)
    (hp : Proportions (N := N) B q)
    (hx : ∀ᶠ i in atTop, ‖X i‖ ≤ 1 ∧ ‖D (N i) - X i * (X i)ᵀ‖ ≤ ε)
    (hc : ∀ᶠ i in atTop, Close (B i) (X i) ε) :
    ∃ (s : Dims) (C : Sq k), Goes s ∧ C.PosSemidef ∧ C.trace ≤ 1 ∧
      Fits (N := N ∘ s) D (fun i => B (s i)) q C ε := by
  have h : ∀ᶠ i in atTop, ∃ Y : Factor k r, ‖Y‖ ≤ 1 ∧
      ‖mask (B i) (X i) - (B i).U * Y‖ ≤ ε := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0),hx,hc,nonempty hp hq]
      with i hn hi hclose hb
    exact representatives hn he hi.1 hclose hb
  obtain ⟨Y,hY⟩ := pick (α := fun _ => Factor k r) (fun _ => 0)
    (P := fun i y => ‖y‖ ≤ 1 ∧ ‖mask (B i) (X i) - (B i).U * y‖ ≤ ε) h
  obtain ⟨Z,s,hz,hs,hlim⟩ := factor_limit Y (hY.mono fun _ hi => hi.1)
  refine ⟨s,Z * Zᵀ,hs,gram_psd Z,?_,?_⟩
  · rw [trace_gram]
    simpa using pow_le_pow_left₀ (norm_nonneg _) hz 2
  exact fits_of_limit (N := N ∘ s) (B := fun i => B (s i)) (X := fun i => X (s i))
    (Y := Y ∘ s) he hq hsum (fun a => (hp a).comp hs) (hs.eventually hx)
    (hs.eventually (hY.mono fun _ hi => hi.2)) hz hlim

def emptyBlocks (n k : ℕ) : Blocks n k where
  J := fun _ => ∅
  disjoint := fun _ _ _ => Finset.disjoint_empty_left _

end Diagonal.Compression

namespace Diagonal.Envelope
open Diagonal.Compression Matrix
open scoped Matrix.Norms.Frobenius

/-- The block compression step of Theorem 16.1, for arbitrary diverging
sequences of dimensions and eventually PSD matrices of trace at most one. -/
theorem compression : Compression := by
  intro D hD N hN ε he hsmall
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / ε^2)
  obtain ⟨l,hl⟩ := partition r he
  obtain ⟨X,hX⟩ := pick (α := fun i => Factor (N i) r) (fun _ => 0)
    (P := fun i x => ‖x‖ ≤ 1 ∧ ‖D (N i) - x * xᵀ‖ ≤ ε) (by
      filter_upwards [hN.eventually hD] with i hi
      exact truncate hi.1 hi.2 he hr.le)
  obtain ⟨B,hB⟩ := pick (α := fun i => Blocks (N i) l) (fun i => emptyBlocks (N i) l)
    (P := fun i b => Close b (X i) ε ∧
      1 - ε^2 ≤ ∑ a, b.propn a ∧ ∑ a, b.propn a ≤ 1) (by
      filter_upwards [hN.eventually (eventually_gt_atTop 0),hX] with i hn hi
      exact hl hn (X i) hi.1)
  obtain ⟨s,k,ι,q,hs,hk,hq,hup,hlo,hp⟩ :=
    extract (N := N) B he hsmall (hB.mono fun _ hi => hi.2)
  obtain ⟨t,C,ht,hc,htr,hfit⟩ := compress_positive (N := N ∘ s) (D := D)
    (B := fun i => restrict (B (s i)) ι) (X := fun i => X (s i)) (hN.comp hs)
    he hq hlo hp (hs.eventually hX) (hs.eventually (hB.mono fun _ hi => hi.1.restrict ι))
  exact ⟨s ∘ t,k,fun i => restrict (B (s (t i))) ι,q,C,hs.comp ht,hk,hq,hup,hc,htr,hfit⟩

end Diagonal.Envelope
