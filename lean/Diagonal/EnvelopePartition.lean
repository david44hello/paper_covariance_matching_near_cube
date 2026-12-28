-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBlocks
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
variable {n k : ℕ}

theorem partition_of_counts (c : Fin k → ℕ) (hc : ∑ i, c i = n) :
    ∃ B : Blocks n k, B.Full ∧ ∀ i, (B.J i).card = c i := by
  let e : (Σ i, Fin (c i)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hc])
  let j (i : Fin k) (x : Fin (c i)) := e ⟨i,x⟩
  let J := fun i => Finset.univ.image (j i)
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro i l hne
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp ha'
    exact hne (congrArg Sigma.fst (e.injective hy.symm))
  refine ⟨⟨J,hd⟩, ?_, ?_⟩
  · intro a
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
    exact ⟨i, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro i
    have hi : Function.Injective (j i) := by
      intro x y h
      exact sigma_mk_injective (β := fun a => Fin (c a)) (i := i) (e.injective h)
    change (Finset.univ.image (j i)).card = _
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- Round down all block sizes and add the unused indices to one block. -/
theorem exact_partition (M : GaussianModel) :
    ∃ B : ∀ n, Blocks n M.k, ExactBlocks M B := by
  let c (n : ℕ) (i : Fin M.k) := ⌊M.p i * n⌋₊
  have hs (n : ℕ) : ∑ i, c n i ≤ n := by
    have h : ∑ i, (c n i : ℝ) ≤ n := by
      calc
        _ ≤ ∑ i, M.p i * n := Finset.sum_le_sum fun i _ =>
          Nat.floor_le (mul_nonneg (M.positive i).le (by positivity))
        _ = _ := by rw [← Finset.sum_mul, M.total, one_mul]
    exact_mod_cast h
  let j : Fin M.k := ⟨0,M.hk⟩
  let d (n : ℕ) := n - ∑ i, c n i
  let m (n : ℕ) (i : Fin M.k) := c n i + if i = j then d n else 0
  have hm (n : ℕ) : ∑ i, m n i = n := by
    simp [m, Finset.sum_add_distrib, d, Nat.add_sub_of_le (hs n)]
  choose B hB hcard using fun n => partition_of_counts (m n) (hm n)
  have hlim (i : Fin M.k) : Tendsto (fun n : ℕ => (c n i : ℝ) / n) atTop (𝓝 (M.p i)) :=
    (tendsto_nat_floor_mul_div_atTop (M.positive i).le).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ => ∑ i, (c n i : ℝ) / n) atTop (𝓝 1) := by
    simpa only [M.total] using tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  have hrem : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => 1 - ∑ i, (c n i : ℝ) / n) atTop (𝓝 0) := by
      simpa using hsum.const_sub 1
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [d, Nat.cast_sub (hs n), Nat.cast_sum, sub_div, Finset.sum_div,
      div_self (show (n : ℝ) ≠ 0 by positivity)]
  refine ⟨B, hB, fun i => ?_⟩
  by_cases hi : i = j
  · simpa [Blocks.propn, hcard, m, hi, add_div] using (hlim i).add hrem
  · simpa [Blocks.propn, hcard, m, hi] using hlim i

theorem eventually_nonempty {M : GaussianModel} {B : ∀ n, Blocks n M.k}
    (h : ExactBlocks M B) : ∀ᶠ n in atTop, ∀ i, ((B n).J i).Nonempty := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(h.2 i).eventually (lt_mem_nhds (M.positive i))] with n hn
  by_contra he
  simp [Blocks.propn, Finset.not_nonempty_iff_eq_empty.mp he] at hn

end Envelope
end Diagonal

