-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeOrient
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
open scoped Matrix.Norms.Frobenius

variable {b : ℝ} {f : Laws} {T : Bases} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

private theorem select_frames {N : Dims} (hN : Goes N) (hf : Regime f b)
    {c a : ℝ} (hc : c < a)
    (ht : Tendsto (fun i => best (f (N i)) (T (N i))) atTop (𝓝 a)) :
    ∃ A : ∀ i, Frame (N i),
      (∀ᶠ i in atTop, Matched (f (N i)) (A i)) ∧
      ∀ᶠ i in atTop, c ≤ hit (T (N i)) (A i) := by
  have h (i : ℕ) : ∃ A : Frame (N i), IsLaw (f (N i)) → c < best (f (N i)) (T (N i)) →
      Matched (f (N i)) A ∧ c ≤ hit (T (N i)) A := by
    by_cases h : IsLaw (f (N i)) ∧ c < best (f (N i)) (T (N i))
    · let _ := h.1.hasMatch
      obtain ⟨A,hA⟩ := exists_lt_of_lt_ciSup
        (f := fun A : Choice (f (N i)) => hit (T (N i)) A.val) h.2
      exact ⟨A.val, fun _ _ => ⟨A.property, hA.le⟩⟩
    · exact ⟨LinearEquiv.refl ℝ _, fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose A hA using h
  have hp := ((hN.eventually hf.1).and (ht.eventually (lt_mem_nhds hc))).mono
    (fun i h => hA i h.1.1 h.2)
  exact ⟨A,hp.mono fun _ h => h.1,hp.mono fun _ h => h.2⟩

theorem upper_for_blocks (hb : 0 < b) (hcross : Crossings)
    (hprep : OrientationPrep b) (hreg : Regression b) (hmax : ShiftMaximum b)
    (hf : Regime f b) (ha : Approx b f T (fun n => (B n).lift M.C))
    (hex : ExactBlocks M B) {N : Dims} (hN : Goes N) {a : ℝ}
    (ht : Tendsto (fun i => best (f (N i)) (T (N i))) atTop (𝓝 a)) :
    a ≤ F b M.p M.C := by
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hc₀ := (F_nonneg hb.le M.p M.C).trans_lt hc
  obtain ⟨A, hm, hhit⟩ := select_frames hN hf hc' ht
  obtain ⟨s,A',W,hs,heq,hr,hK,hvu⟩ := hprep M B hex f T hf ha N hN A hm ⟨c,hc₀,hhit⟩
  let L := N ∘ s
  have hL : Goes L := hN.comp hs
  let P := fun i => perturb (T (L i)) (A' i)
  let R := fun i => goodRows (P i)
  let V := fun i => project b (B (L i)) (R i)
  obtain ⟨u,μ,hu,hμ,hproj⟩ := hreg L hL M.k (fun i => B (L i)) M.p V (M.C + W.val)
    M.positive (fun i => hex.1 _) (fun j => (hex.2 j).comp hL) hK hvu
  let _ := hμ
  have hstrict := (noise_bound hmax M.p (M.C + W.val) M.positive μ).trans_lt
    ((payoff_le_F hb.le M.p M.C W).trans_lt hc)
  obtain ⟨η,hη,hη'⟩ := exists_between hstrict
  have hcross' := hcross L hL (fun i => T (L i)) A' (fun i => small (P i)) hr
    (c - η) (sub_pos.mpr hη')
  have hle : ∀ᶠ i in atTop, η ≤ projectedMean b (B (L i)) (V i) := by
    filter_upwards [hs.eventually hhit, heq, hcross', hL.eventually (eventually_gt_atTop 0)]
      with i hh he hx hn
    have hy : c ≤ hit (T (L i)) (A' i) := hh.trans_eq he
    have hz : hit (T (L i)) (A' i) ≤ shiftMean (R i) + (c - η) := hx.1
    exact le_trans (by linarith : η ≤ shiftMean (R i)) (projected_bound hb hn _ _)
  exact hη.not_ge (ge_of_tendsto hproj (hu.eventually hle))

/-- In an exact block model every subsequential lower and upper limit gives
the same Gaussian value. No maximizer need exist in either supremum. -/
theorem exact_limit (hb : 0 < b) (hcross : Crossings) (hrot : Rotations b)
    (hclt : BlockCLT b) (hprep : OrientationPrep b) (hreg : Regression b)
    (hmax : ShiftMaximum b) (hf : Regime f b)
    (ha : Approx b f T (fun n => (B n).lift M.C)) (hex : ExactBlocks M B) :
    Tendsto (fun n => 1 - dc (f n)) atTop (𝓝 (F b M.p M.C)) := by
  let x (n : ℕ) := 1 - dc (f n)
  have hbounds := hf.1.mono fun _ hn => dc_range hn.1
  have hlo : IsBoundedUnder (· ≥ ·) atTop x :=
    isBoundedUnder_of_eventually_ge (hbounds.mono fun _ hn => hn.1)
  have hhi : IsBoundedUnder (· ≤ ·) atTop x :=
    isBoundedUnder_of_eventually_le (hbounds.mono fun _ hn => hn.2)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ hhi hlo
  · obtain ⟨N,hlim,hN⟩ := exists_seq_tendsto_liminf hhi.isCoboundedUnder_ge hlo
    have hbest := best_along hf hb ha hN (a := liminf x atTop) hlim
    have hl := lower_for_blocks hcross hrot hclt hf ha hN le_rfl M.positive M.psd
      M.tr.le (exact_fits hex N hN) hbest
    simpa only [mul_zero, add_zero] using hl
  · obtain ⟨N,hlim,hN⟩ := exists_seq_tendsto_limsup hlo.isCoboundedUnder_le hhi
    exact upper_for_blocks hb hcross hprep hreg hmax hf ha hex hN
      (best_along hf hb ha hN hlim)

end Envelope
end Diagonal

