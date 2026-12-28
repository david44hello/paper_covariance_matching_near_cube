-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderSelect

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Envelope (rowLen identityFrame hit shiftMean)
open Crossing (total diagSum)

theorem Good.diagonal {p s : ℝ} (h : Good n p s) {A : Frame n}
    (he : mat A * (mat A)ᵀ = M n s) :
    sumDiag A ≤ 108 * order n p ∧ ∀ i j, |err A i j| ≤ 324 * order n p := by
  have hp := h.small
  have hn := h.dim
  have hs : 3 ≤ s := by
    have ht := threshold_sq (by omega) h.level h.mass h.pos (by linarith [h.large])
    nlinarith [h.large,h.level]
  have hb : 3 ≤ s * Real.sqrt n := hs.trans (le_mul_of_one_le_right h.level.le
    (by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))))
  let d := D (n-2) (s*Real.sqrt n)
  have h1 : d ≤ B (n-2) (s*Real.sqrt n) := D_le (by omega) hb
  have h2 : B (n-2) (s*Real.sqrt n) ≤ 3*d := B_le (by omega) hb
  have hd : 0 ≤ d := by linarith
  have hi (i : Fin n) : (1-p) * |err A i i| = d := by
    rw [err,he,← neg_sub 1 (M n s), Matrix.neg_apply,abs_neg,
      ← abs_of_pos (by linarith : 0 < 1-p), ← abs_mul, pair_formula hn h.level h.mass,
      ite_eq_left (Eq.refl i), abs_of_nonneg hd]
  have hx : (1-p) * sumDiag A = T n s := by
    rw [sumDiag, Finset.mul_sum, T_eq hn h.level h.mass]
    simp only [hi,Finset.sum_const, Finset.card_univ,Fintype.card_fin, nsmul_eq_mul]
    rfl
  constructor
  · have hh : 0 ≤ sumDiag A := by unfold sumDiag; positivity
    nlinarith [h.bound.2.2.1]
  intro i j
  rw [err,he]
  apply le_trans _ h.bound.2.2.2.2
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  exact (Finset.single_le_sum (f:=fun k => (M n s-1) i k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun k => ∑ l, (M n s-1) k l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem bounded_rows (hb : SmallBall) (ha : Axes) {ε : ℝ} (hε : 0 < ε) :
    ∃ K r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → ∀ p s, Good m p s → order m p ≤ r →
    ∀ A : Frame m, Matched (raw m s) A → ε ≤ hit (identityFrame m) A →
      Real.sqrt m * order m p ≤ K := by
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
  refine ⟨6400*(K+W), min (η/324) (δ/108), by positivity,N,?_⟩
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
  apply (hg.row_scale he').trans
  exact mul_le_mul_of_nonneg_left (hK.trans (add_le_add le_rfl ht)) (by norm_num)


variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

theorem vanishing (hb : SmallBall) (hx : Axes) (ha : small a) (h : TwoCapFamily a t A f)
    (hd : Tendsto (fun n : ℕ => Real.sqrt n * a n * Real.log (Real.exp 1 / a n)) atTop atTop) :
    Tendsto (fun n => ec (f n)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,r,hr,N,hK⟩ := bounded_rows hb hx (by positivity : 0 < ε/4)
  filter_upwards [good ha h,h,(cap_law h).2,gap_order ha h,eventually_ge_atTop N,
    (order_zero ha).eventually_le_const hr,(diverges ha h hd).eventually (eventually_gt_atTop K),
    ha.2.eventually_le_const (by positivity : (0:ℝ) < ε/4)]
    with n hg hn hl hgap hN ho hk hp
  have he := dc_ec hl.1 hl.2.1 hl.2.2 ((by have := hg.nonneg; positivity :
    0 ≤ order n (a n)/20000).trans hgap.1)
  have hh : 1-ε/2 ≤ dc (f n) := by
    let := hl.1.hasMatch
    apply le_ciInf
    rintro ⟨B,hB⟩
    dsimp only
    rw [hn.2.2.2.2,linear_image_density] at hB ⊢
    rw [tv_map]
    let P := B.trans (A n).symm
    have hm : Matched (raw n (t n)) P := pull_match (caps_body n hg.level).1.isLaw _ _ hB
    have hv : hit (identityFrame n) P < ε/4 :=
      lt_of_not_ge (fun hv => hk.not_ge (hK hN _ _ hg ho P hm hv))
    have hq : hit (identityFrame n) P = ∫ x in Q n, reference P x := by
      rw [hit,show ⇑(identityFrame n) = id from rfl, Set.image_id]
    rw [hq] at hv
    have hu := Envelope.tv_outside (Q_body n) (reference_isLaw P)
    have hz := integral_add_compl (Q_body n).1.measurableSet (reference_isLaw P).integrable
    rw [(reference_isLaw P).mass] at hz
    change _ ≤ tv (raw n (t n)) (reference P)
    linarith only [hv,hz,hp,hu.trans (triangle hg.level hg.mass P)]
  rw [Real.dist_eq,← he, abs_of_nonpos (sub_nonpos.mpr (Match.dc_le_one hl.1))]
  linarith

end Diagonal.Transition.CapOrder
