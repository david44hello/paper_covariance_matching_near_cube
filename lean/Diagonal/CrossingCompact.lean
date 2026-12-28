-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingIdentity
public import Diagonal.CrossingUpper
public import Diagonal.CapOrderVanish

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)
open CapOrder

/-- Quantitative boundedness of the row sum, retaining the new frame.
This uses the same selection argument as §13's CapOrder.bounded_rows. -/

theorem reorient (hb : SmallBall) (ha : Axes) {ε : ℝ} (hε : 0 < ε) :
    ∃ K r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → ∀ p s, CapOrder.Good m p s → order m p ≤ r →
    ∀ A : Frame m, Matched (raw m s) A → ε ≤ hit (identityFrame m) A →
      ∃ B : Frame m, reference B = reference A ∧ total (mat B - 1) Finset.univ ≤ K := by
  obtain ⟨u,hu,hb⟩ := hb (ε/4) (by positivity)
  let W := 8 / (u*ε)
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨v,hv,N,hcross⟩ := finite_cross (W+1) (ε/4) (by positivity)
  let δ := min 1 (min v (1/(W+2)))
  have hd : 0 < δ := by unfold δ; positivity
  have hdv : δ ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hdw : δ * (W+2) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < W+2)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η,K,hη,hA⟩ := ha ε hε δ hd
  refine ⟨K+W, min (η/324) (δ/108), by positivity,N,?_⟩
  intro m hm p s hg hr A hma hhit
  have hn := hg.dim
  have he := gram_eq hma (Eq.refl (reference A))
  have hs := hg.diagonal he
  obtain ⟨B,hB,hK⟩ := hA (by omega : 0 < m) A
    (fun i j => (hs.2 i j).trans (by linarith [le_trans hr (min_le_left _ _)])) hhit
  have he' := gram_eq hma hB
  have hd' : sumDiag B ≤ δ := (hg.diagonal he').1.trans
    (by linarith [le_trans hr (min_le_right _ _)])
  have hb' : ε ≤ hit (identityFrame m) B := by rw [hit,hB]; exact hhit
  let P := mat B-1
  have ht : total P (closeRows P δ) ≤ W := by
    by_contra! hh
    obtain ⟨I,hI,hlo,hhi⟩ := select_weight (closeRows P δ) (rowLen P) W
      (fun i hi => (Finset.mem_filter.mp hi).2.trans (min_le_left _ _)) hh.le hw.le
    have hrow (i) (hi : i ∈ I) : rowLen P i ≤ δ := (Finset.mem_filter.mp (hI hi)).2
    have hc := hcross hm B I hhi (fun i hi => (hrow i hi).trans hdv) (hd'.trans hdv)
    have hds : diagSum P I ≤ 1 := (diag_sum B I hrow).trans (by
      change sumDiag B + δ * (∑ i ∈ I, rowLen P i) ≤ 1
      linarith only [hd',hdw,mul_le_mul_of_nonneg_left hhi hd.le])
    have hest := shift_estimate P I (by positivity : 0 < ε/4) hu (hb (n:=m))
    have hex : ε/2 ≤ shiftMean (Envelope.erase P I) - ε/4 := by
      unfold P; linarith
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hlo hu.le) hex
      (by positivity) (mul_nonneg hu.le (Crossing.total_nn P I))
    have hid : u*W*(ε/2) = 4 := by unfold W; field_simp; ring
    change u*W*(ε/2) ≤ u*total P I*_ at hmul
    linarith only [hmul,hid,hds,hest]
  exact ⟨B,hB,hK.trans (add_le_add le_rfl ht)⟩

theorem pull_hit (A O : Frame n) :
    hit A O = hit (identityFrame n) (O.trans A.symm) := by
  rw [hit_eq,hit_eq,perturb_eq,perturb]
  have hh : mat (O.trans A.symm) = mat A.symm * mat O := by
    unfold mat
    rw [← LinearMap.toMatrix'_comp]
    rfl
  rw [hh]

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} {b : ℝ}

theorem raw_match (h : TwoCapFamily a t A f) : ∀ᶠ n in atTop,
    ∀ O : Frame n, Orthogonal O → Matched (raw n (t n)) (O.trans (A n).symm) := by
  filter_upwards [h,(cap_law h).2] with n hn hi O ho
  have hm := (matched_iff hi.2.1 O).mpr ho
  rw [hn.2.2.2.2,linear_image_density] at hm
  exact pull_match (caps_body _ hn.1).1.isLaw _ _ hm

theorem hit_upper (hb : 0 < b) (ha : Transition.small a) (h : TwoCapFamily a t A f)
    (hr : Rates (Entries.r a t) (Entries.q a t) b)
    (hsb : SmallBall) (hx : Axes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ O : Frame n, Orthogonal O → hit (A n) O ≤ Phi b + ε := by
  obtain ⟨K,ρ,hρ,N,hK⟩ := reorient hsb hx hε
  by_contra hbad
  have hh (i : ℕ) : ∃ m : ℕ, i ≤ m ∧ ∃ B : Frame m,
      total (mat B - 1) Finset.univ ≤ K ∧
      gramForm (perturb (identityFrame m) B) (Entries.r a t m) (Entries.q a t m) ∧
      Phi b + ε < hit (identityFrame m) B := by
    have he : ∃ᶠ m in atTop, ¬∀ O : Frame m, Orthogonal O → hit (A m) O ≤ Phi b + ε :=
      by simpa only [Filter.Frequently,not_not] using hbad
    obtain ⟨m,hm,h1,h2,h3,h4,h5,h6⟩ := (he.and_eventually ((eventually_ge_atTop i).and
      ((eventually_ge_atTop N).and ((good ha h).and
      (((order_zero ha).eventually_le_const hρ).and ((raw_match h).and
      (Entries.eq_gram ha h))))))).exists
    push Not at hm
    obtain ⟨O,ho,hO⟩ := hm
    rw [pull_hit] at hO
    have hmo := h5 O ho
    obtain ⟨B,hB,hKB⟩ := hK h2 _ _ h3 h4 _ hmo
      ((le_add_of_nonneg_left (phi_nn b)).trans hO.le)
    refine ⟨m,h1,B,hKB,?_,?_⟩
    · intro j k
      rw [perturb_eq,show 1 + (mat B-1) = mat B by abel,gram_eq hmo hB]
      exact h6 j k
    · rw [hit,hB]; exact hO
  choose m hm B hk hg hbad' using hh
  have htop : Goes m := tendsto_atTop_mono hm tendsto_id
  have hbnd : ∀ᶠ i in atTop, total (perturb (identityFrame (m i)) (B i)) Finset.univ ≤ K := by
    simp_rw [perturb_eq]
    exact Eventually.of_forall hk
  obtain ⟨i,hi⟩ := (oriented_upper htop hr hb (fun i => identityFrame (m i)) B
    (Eventually.of_forall hg) hbnd ε hε).exists
  exact (hbad' i).not_ge hi

end Diagonal.Transition.Crossing
