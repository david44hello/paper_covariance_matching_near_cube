-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.RotateSequence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Correction
open Envelope
variable {k : ℕ} {N : Dims} {b ε : ℝ} {B : ∀ i, Blocks (N i) k}
  {q : V k} {D : Matrices} {C : Sq k}

theorem proportion_facts (hN : Goes N) (hfit : Fits (N := N) D B q C ε)
    (hq : ∀ j, 0 < q j) (he : 0 ≤ ε) :
    (∀ᶠ i in atTop, ∀ j, ((B i).J j).Nonempty) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      Real.sqrt (omitted (B i)).card / Real.sqrt (N i) ≤ ε + δ := by
  have hn := hN.eventually (eventually_gt_atTop 0)
  constructor
  · apply eventually_all.mpr
    intro j
    filter_upwards [(hfit.1 j).eventually_const_lt (hq j)] with i hi
    by_contra! hz
    simp [Blocks.propn,hz] at hi
  have hs := (tendsto_finsetSum Finset.univ (fun j _ => hfit.1 j)).const_sub 1
  have hlim := hs.sqrt
  have h : Real.sqrt (1 - ∑ j, q j) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨he,by linarith only [hfit.2.1]⟩
  intro δ hδ
  filter_upwards [hn,hlim.eventually_lt_const (h.trans_lt (lt_add_of_pos_right _ hδ))] with i hi hl
  rw [← Real.sqrt_div (Nat.cast_nonneg _),omitted_proportion _ hi]
  exact hl.le

theorem blocks_compare (hN : Goes N) (hfit : Fits (N := N) D B q C ε)
    (hq : ∀ j, 0 < q j) (he : 0 ≤ ε)
    (hd : ∀ᶠ i in atTop, (D (N i)).PosSemidef ∧ (D (N i)).trace ≤ 1)
    (hb : 0 < b) (W : Skew k) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      let s := -b / Real.sqrt (N i)
      rows (s • target (B i) (D (N i)) W - s • (B i).lift (C + W.val)) ≤ 10*b*ε + δ := by
  intro δ hδ
  let η := δ/(4*b)
  have hη : 0 < η := by unfold η; positivity
  have hb' : 4*b*η = δ := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hd,hfit.2.2 η hη,(proportion_facts hN hfit hq he).2 η hη,
    hN.eventually (eventually_gt_atTop 0)] with i hi hl hm hn
  dsimp only
  have hs : 0 < Real.sqrt (N i) := by positivity
  rw [← smul_sub,rows_smul,abs_div,abs_neg,abs_of_pos hb,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left
    (discrepancy (B i) hi.1 hi.2 C W) (div_pos hb hs).le).trans ?_
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hs.ne',
    show b / Real.sqrt (N i) * (3 * Real.sqrt (omitted (B i)).card) =
      3*b*(Real.sqrt (omitted (B i)).card / Real.sqrt (N i)) by ring]
  linarith only [hb',mul_le_mul_of_nonneg_left hl hb.le,
    mul_le_mul_of_nonneg_left hm hb.le,mul_nonneg hb.le he]

theorem row_rotations (hb : 0 < b) : RowRotations b := by
  intro f T D hf ha N hN k B q C ε he hq _ _ hfit W
  let v := fun i => b / Real.sqrt (N i)
  let Z := fun i => target (B i) (D (N i)) W
  have hn := hN.eventually (eventually_gt_atTop 0)
  have hp : ∀ᶠ i in atTop, 0 < v i := hn.mono fun i hi => by unfold v; positivity
  have hv : Tendsto v atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have hs : Tendsto (fun i => Real.sqrt (N i)*v i) atTop (𝓝 b) := by
    refine tendsto_const_nhds.congr' (hn.mono fun i hi => ?_)
    exact (mul_div_cancel₀ _ (by positivity : Real.sqrt (N i) ≠ 0)).symm
  have hd := hN.eventually ha.2.1
  have hh := (proportion_facts hN hfit hq he).1
  have hz : ∀ᶠ i in atTop, ‖Z i‖ ≤ 2+‖W.val‖ ∧
      Z i + (Z i)ᵀ = D (N i) + D (N i) := by
    filter_upwards [hd,hh] with i hi hi'
    exact ⟨target_norm _ hi' hi.1 hi.2 W,target_sym _ hi.1 W⟩
  have hdiag : ∀ᶠ i in atTop, ‖Z i‖ ≤ 2+‖W.val‖ ∧ diagCost (Z i) ≤ 1 := by
    filter_upwards [hd,hz] with i hi hi'
    exact ⟨hi'.1,target_diagonal _ hi.1 hi.2 W⟩
  have herr : Tendsto (fun i =>
      ‖normalizedCov (f (N i)) (T (N i)) - 1 + (2*v i) • D (N i)‖ / v i)
      atTop (𝓝 0) := by
    have h := (ha.2.2.comp hN).div_const b
    rw [zero_div] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply,v,← mul_div_assoc,div_div_eq_mul_div]
    ring
  obtain ⟨A,hmatch,hA⟩ := realize (N := N) (fun i => f (N i)) (fun i => T (N i))
    (fun i => D (N i)) Z (hN.eventually (hf.1.mono fun _ h => h.1)) hp hv hz herr
  obtain ⟨hr,hl⟩ := regular (N := N) (fun i => perturb (T (N i)) (A i)) Z hp hv hs hdiag hA
  refine ⟨A,hmatch,hr,?_⟩
  intro δ hδ
  filter_upwards [hl.eventually_lt_const (half_pos hδ),blocks_compare hN hfit hq he hd hb W _
    (half_pos hδ)] with i hi hi'
  let R := erase (perturb (T (N i)) (A i)) Finset.univ
  let S := (-b / Real.sqrt (N i)) • Z i
  let L := (-b / Real.sqrt (N i)) • (B i).lift (C + W.val)
  change rows (R-L) ≤ _
  have hr' : rows (R-S) < δ/2 := by
    simpa only [S,R,neg_div,v] using hi
  have hh' : rows (S-L) ≤ 10*b*ε+δ/2 := hi'
  have ht := rows_add (R-S) (S-L)
  rw [sub_add_sub_cancel] at ht
  linarith only [hr',hh',ht]

theorem rotations (hb : 0 < b) : Rotations b := rotations_of_rows (row_rotations hb)

end Diagonal.Correction
