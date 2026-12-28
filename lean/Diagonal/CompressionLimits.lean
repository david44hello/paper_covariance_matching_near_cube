-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompressionCells
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Compression
open Envelope Matrix
open scoped Matrix.Norms.Frobenius
variable {n r k : ℕ} {ε : ℝ}

variable {l : ℕ} {N : Dims}

def restrict (B : Blocks n l) (ι : Fin k ↪ Fin l) : Blocks n k where
  J := fun a => B.J (ι a)
  disjoint := fun _ _ h => B.disjoint (ι.injective.ne h)

theorem Close.restrict {B : Blocks n l} {X : Factor n r} (hc : Close B X ε)
    (ι : Fin k ↪ Fin l) : Close (restrict B ι) X ε := fun a => hc (ι a)

theorem positive_part (p : V l) (hp : ∀ a, 0 ≤ p a) (hs : 0 < ∑ a, p a) :
    ∃ (k : ℕ) (ι : Fin k ↪ Fin l), 0 < k ∧ (∀ a, 0 < p (ι a)) ∧
      (∑ a, p (ι a)) = ∑ a, p a := by
  let s := Finset.univ.filter fun a => 0 < p a
  have he : ∑ a ∈ s, p a = ∑ a, p a := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    exact le_antisymm (le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (hp i)
  have hpos : 0 < s.card := by
    by_contra! h
    have hz : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [← he,hz,Finset.sum_empty] at hs
    exact lt_irrefl _ hs
  let e := (Fintype.equivFin ↥s).symm
  let ι := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  refine ⟨_,ι,by simpa using hpos,fun i => (Finset.mem_filter.mp (e i).property).2,?_⟩
  rw [← he,← Finset.sum_coe_sort s]
  exact Equiv.sum_comp e (fun i : ↥s => p i)

theorem prop_range (B : Blocks n l) : B.propn ∈ Icc (0 : V l) (fun _ => 1) := by
  constructor
  · intro i
    change 0 ≤ ((B.J i).card:ℝ) / n
    positivity
  intro i
  change ((B.J i).card:ℝ) / n ≤ 1
  cases n with
  | zero => simp
  | succ n =>
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show (B.J i).card ≤ n+1 by simpa using (B.J i).card_le_univ)

/-- Extract the proportions first. Dropping the zero-limit cells leaves
the limiting total unchanged, even when their union is nonempty at every stage. -/
theorem extract (B : ∀ i, Blocks (N i) l) (hp : 0 < ε) (he : ε < 1/2)
    (ht : ∀ᶠ i in atTop, 1 - ε^2 ≤ ∑ a, (B i).propn a ∧ ∑ a, (B i).propn a ≤ 1) :
    ∃ (s : Dims) (k : ℕ) (ι : Fin k ↪ Fin l) (q : V k), Goes s ∧ 0 < k ∧
      (∀ a, 0 < q a) ∧ (∑ a, q a) ≤ 1 ∧ 1 - ε^2 ≤ ∑ a, q a ∧
      Proportions (N := N ∘ s) (fun i => restrict (B (s i)) ι) q := by
  obtain ⟨p,hp',s,hs,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => (B i).propn) (fun i => prop_range (B i))
  have hsum : Tendsto (fun i => ∑ a, (B (s i)).propn a) atTop (𝓝 (∑ a, p a)) :=
    tendsto_finsetSum _ fun a _ => tendsto_pi_nhds.mp hlim a
  have h := hs.tendsto_atTop.eventually ht
  have hlo := ge_of_tendsto hsum (h.mono fun _ hi => hi.1)
  have hup := le_of_tendsto hsum (h.mono fun _ hi => hi.2)
  obtain ⟨k,ι,hk,hpos,heq⟩ := positive_part p (fun a => hp'.1 a)
    (lt_of_lt_of_le (by nlinarith : 0 < 1 - ε^2) hlo)
  refine ⟨s,k,ι,fun a => p (ι a),hs.tendsto_atTop,hk,hpos,heq.trans_le hup,
    hlo.trans_eq heq.symm,fun a => ?_⟩
  exact tendsto_pi_nhds.mp hlim (ι a)

theorem nonempty {B : ∀ i, Blocks (N i) k} {q : V k} (h : Proportions (N := N) B q)
    (hp : ∀ a, 0 < q a) : ∀ᶠ i in atTop, ∀ a, ((B i).J a).Nonempty := by
  apply eventually_all.mpr
  intro a
  filter_upwards [(h a).eventually (lt_mem_nhds (hp a))] with i hi
  by_contra he
  simp [Blocks.propn, Finset.not_nonempty_iff_eq_empty.mp he] at hi

/-- The fixed-size factors are compact in the Frobenius norm. -/
theorem factor_limit (Y : ℕ → Factor k r) (hy : ∀ᶠ i in atTop, ‖Y i‖ ≤ 1) :
    ∃ (Z : Factor k r) (s : Dims), ‖Z‖ ≤ 1 ∧ Goes s ∧ Tendsto (Y ∘ s) atTop (𝓝 Z) := by
  have h : ∀ᶠ i in atTop, Y i ∈ Metric.closedBall (0 : Factor k r) 1 := by
    simpa using hy
  obtain ⟨Z,hz,s,hs,hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq' (x := Y) h.frequently
  exact ⟨Z,s,by simpa using hz,hs.tendsto_atTop,hlim⟩

end Diagonal.Compression
