-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ} {P : LawOn n} {B ρ R e : ℝ} {D : ℕ → Block n}

structure Estimate (f : Density n) (R e : ℝ) : Prop where
  off : Off f e
  upper : ∀ x, f x ≤ (1+e)*ht n
  lower : ∀ x : V n, (∀ i, |x i| ≤ R) → (1-e)*ht n ≤ f x

lemma along (h : Regime B ρ D) (hw : Weak D P)
    (hR : 0 ≤ R) (hR' : R < 1) (he : 0 < e) :
    ∀ᶠ m in atTop, Estimate (D m).f R e := by
  have ho (i j : Fin n) : ∀ᶠ m in atTop, i ≠ j → |cov (D m).f i j| ≤ e := by
    by_cases hij : i = j
    · exact .of_forall fun _ hn => (hn hij).elim
    have hh := (cov_limit h hw i j).abs
    rw [off_limit h hw hij,abs_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds he)] with m hm
    exact fun _ => hm.le
  have hl : (1-e)*ht n < ht n := by linarith [mul_pos he (ht_pos n)]
  obtain ⟨L,hL,hL'⟩ := exists_between (max_lt (ht_pos n) hl)
  have hu : ht n < (1+e)*ht n := by linarith [mul_pos he (ht_pos n)]
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ho i)),
    lower_seq h hw (max_lt_iff.mp hL).1 hL' hR hR',
    upper_seq h hw hu] with m hm hl' hu'
  exact ⟨hm,hu',fun x hx => (max_lt_iff.mp hL).2.le.trans (hl' x hx)⟩

/-- Fixed-dimensional flatness, with pointwise bounds at every
coordinate of the specified upper semicontinuous representative. -/
theorem fixed (n : ℕ) (hB : 4 ≤ B) (hr : 0 < ρ) (hr' : ρ < 1)
    (hR : 0 ≤ R) (hR' : R < 1) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Density n, IsLaw p → OnCube p → Pair p ρ →
      z B p ≤ δ → Estimate p R e := by
  by_contra! hn
  have h (m : ℕ) : ∃ d : Block n, Pair d.f ρ ∧ z B d.f ≤ 1/((m:ℝ)+1) ∧
      ¬ Estimate d.f R e := by
    obtain ⟨f,hf,ho,hp,hz,hh⟩ := hn (1/((m:ℝ)+1)) (by positivity)
    exact ⟨⟨f,hf,ho⟩,hp,hz,hh⟩
  choose D hd using h
  have hs : Regime B ρ D := ⟨hB,hr,hr',fun m => (hd m).1,
    squeeze_zero (fun m => (D m).zpos hB) (fun m => (hd m).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨P,k,hk,hw⟩ := compact_block D
  obtain ⟨m,hm⟩ := (along (hs.subseq hk) hw hR hR' he).exists
  exact (hd (k m)).2.2 hm

end Diagonal.FlatLimit
