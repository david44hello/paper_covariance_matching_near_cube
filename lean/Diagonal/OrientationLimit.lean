-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OrientationDiscard
public import Diagonal.CrossingUpper

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace Diagonal.Envelope.Orientation
open Matrix
open Diagonal.Transition.Crossing (total cutoff cutoff_zero sqrt_top)

variable {b K L : ℝ} {N : Dims} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

theorem skew_limit (hb : 0 < b) {Z : Sq M.k} (hz : Z + Zᵀ + (2*b) • M.C = 0) :
    ∃ W : Skew M.k, (-1/b) • Z = M.C + W.val := by
  let A := (-1/b) • Z
  have h : A + Aᵀ = M.C + M.C := by
    unfold A
    rw [transpose_smul,← smul_add,eq_neg_of_add_eq_zero_left hz,smul_neg,smul_smul,
      show -1/b * (2*b) = -2 by field_simp,neg_smul,neg_neg,two_smul]
  have hw : (A - M.C)ᵀ = -(A - M.C) := by
    rw [transpose_sub,(isHermitian_iff_isSymm.mp M.psd.isHermitian).eq]
    calc
      _ = A + Aᵀ - A - M.C := by abel
      _ = _ := by rw [h]; abel
  exact ⟨⟨A - M.C,hw⟩,by change A = M.C + (A - M.C); abel⟩

/-- Extract the limit of the full compressed perturbation, pass the
symmetric identity to the limit, then transfer it to the trimmed rows. -/
theorem compact_skew (hb : 0 < b) (X Y : ℕ → Sq M.k)
    (hx : ∀ᶠ i in atTop, ‖X i‖ ≤ K)
    (hsym : Tendsto (fun i => ‖X i + (X i)ᵀ + (2*b) • M.C‖) atTop (𝓝 0))
    (htrim : Tendsto (fun i => ‖X i - Y i‖) atTop (𝓝 0)) :
    ∃ (s : Dims) (W : Skew M.k), Goes s ∧
      Tendsto (fun i => (-1/b) • Y (s i)) atTop (𝓝 (M.C + W.val)) := by
  have h : ∀ᶠ i in atTop, X i ∈ Metric.closedBall (0 : Sq M.k) K := by simpa using hx
  obtain ⟨Z,_,s,hs,hZ⟩ := (isCompact_closedBall _ _).tendsto_subseq' (x := X) h.frequently
  have ht := hs.tendsto_atTop
  have htr : Tendsto (fun i => (X (s i))ᵀ) atTop (𝓝 Zᵀ) :=
    (continuous_id.matrix_transpose.tendsto Z).comp hZ
  have hz : Z + Zᵀ + (2*b) • M.C = 0 := norm_eq_zero.mp
    (tendsto_nhds_unique (((hZ.add htr).add_const ((2*b) • M.C)).norm) (hsym.comp ht))
  obtain ⟨W,hw⟩ := skew_limit hb hz
  have hy : Tendsto (Y ∘ s) atTop (𝓝 Z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hlim := (htrim.comp ht).add (tendsto_iff_norm_sub_tendsto_zero.mp hZ)
    rw [add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    exact Eventually.of_forall fun i => by
      simpa only [Function.comp_apply,norm_sub_rev (Y (s i)) (X (s i))] using
        norm_sub_le_norm_sub_add_norm_sub (Y (s i)) (X (s i)) Z
  refine ⟨s,W,ht,?_⟩
  rw [← hw]
  exact hy.const_smul _

variable {G : Matrices} {P : ∀ i, Sq (N i)}

theorem symmetric_zero (hB : ExactBlocks M B) (hN : Goes N)
    (hex : Expansion b G (fun n => (B n).lift M.C))
    (hg : ∀ᶠ i in atTop, P i + (P i)ᵀ + P i * (P i)ᵀ = G (N i) - 1)
    (hl : 0 ≤ L) (hx : ∀ᶠ i in atTop, ∀ j, length (scaled (B (N i))) j ≤ L)
    (hk : ∀ᶠ i in atTop, total (P i) Finset.univ ≤ K) :
    Tendsto (fun i => ‖compressed (B (N i)) (P i) +
      (compressed (B (N i)) (P i))ᵀ + (2*b) • M.C‖) atTop (𝓝 0) := by
  have ht := (((hex.2.comp hN).const_mul (Real.sqrt M.k)).mul_const (Real.sqrt M.k)).add
    ((tendsto_inv_atTop_zero.comp (sqrt_top hN)).mul_const ((L*K)*(L*K)))
  simp only [mul_zero,zero_mul,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hN.eventually (eventually_nonempty hB),
    hg,hx,hk] with i hn hu hgi hxi hki
  exact symmetric_bound hn b hu hgi hxi hl hki

theorem discard_zero (hb : 0 < b) (hB : ExactBlocks M B) (hN : Goes N)
    (hex : Expansion b G (fun n => (B n).lift M.C))
    (hg : ∀ᶠ i in atTop, P i + (P i)ᵀ + P i * (P i)ᵀ = G (N i) - 1)
    (hl : 0 ≤ L) (hx : ∀ᶠ i in atTop, ∀ j, length (scaled (B (N i))) j ≤ L)
    (hK : 0 ≤ K) (hk : ∀ᶠ i in atTop, total (P i) Finset.univ ≤ K) :
    Tendsto (fun i => ‖compressed (B (N i)) (P i) -
      compressed (B (N i)) (goodRows (P i))‖) atTop (𝓝 0) := by
  let H := (1+2*b)*Real.sqrt M.k + L*K + K*(L*K)
  have hh : 0 ≤ H := by unfold H; positivity
  have hc := cutoff_zero hN
  have ht := ((((hc.pow 2).mul_const L).add (hc.mul_const H)).mul_const K).const_mul L
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hN.eventually (eventually_nonempty hB),
    hN.eventually hex.1,hN.eventually (hex.2.eventually_le_const zero_lt_one),
    hg,hx,hk] with i hn hu hd he hgi hxi hki
  have hG := gram_bound hn hb hd.1 hd.2 he
  exact discard_bound hn hl hh hxi (right_bound hgi hG (norm_U hu) hxi hl hki) hki

theorem projection_limit (hb : 0 < b) (hB : ExactBlocks M B) (hN : Goes N)
    (hex : Expansion b G (fun n => (B n).lift M.C))
    (hg : ∀ᶠ i in atTop, P i + (P i)ᵀ + P i * (P i)ᵀ = G (N i) - 1)
    (hK : 0 ≤ K) (hk : ∀ᶠ i in atTop, total (P i) Finset.univ ≤ K) :
    ∃ (s : Dims) (W : Skew M.k), Goes s ∧
      (∃ C : ℝ, ∀ᶠ i in atTop, ‖project b (B (N (s i))) (goodRows (P (s i)))‖ ≤ C) ∧
      Tendsto (fun i => project b (B (N (s i))) (goodRows (P (s i))) * (B (N (s i))).U)
        atTop (𝓝 (M.C + W.val)) := by
  obtain ⟨L,hl,hx⟩ := scaled_bound hB
  have hx' := hN.eventually hx
  let X (i : ℕ) := compressed (B (N i)) (P i)
  let Y (i : ℕ) := compressed (B (N i)) (goodRows (P i))
  have hbound : ∀ᶠ i in atTop, ‖X i‖ ≤ L*K * Real.sqrt M.k := by
    filter_upwards [hx',hk,hN.eventually (eventually_nonempty hB)] with i hxi hki hu
    exact (frobenius_norm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (left_bound hxi hl hki) (norm_nonneg _)).trans_eq
        (by rw [norm_U hu]))
  obtain ⟨s,W,hs,hlim⟩ := compact_skew hb X Y hbound
    (symmetric_zero hB hN hex hg hl hx' hk) (discard_zero hb hB hN hex hg hl hx' hK hk)
  refine ⟨s,W,hs,⟨1/b * (L*K),?_⟩,?_⟩
  · filter_upwards [hs.eventually hx',hs.eventually hk] with i hxi hki
    exact project_norm hb hxi hl hki
  · simp_rw [project_eq,Matrix.smul_mul]
    exact hlim

end Diagonal.Envelope.Orientation
