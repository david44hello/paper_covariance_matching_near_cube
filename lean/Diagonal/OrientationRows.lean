-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCuts
public import Diagonal.CrossingCompact
public import Diagonal.EnvelopeOrient

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace Diagonal.Envelope.Orientation
open Matrix
open LogConcaveEntropy278.Affine (mat)
open Diagonal.Transition.CapOrder (err sumDiag closeRows gram_same small_ball
  select_weight shift_estimate finite_cross diag_sum)
open Diagonal.Transition.Crossing (total total_nn row_nn diagSum diagSum_nn cutoff
  cutoff_zero pull_hit)

variable {n : ℕ} {b K : ℝ}

/-- The selection argument of §14 with general Gram data. The two tolerances
control individual Gram entries and the absolute diagonal sum, respectively. -/
theorem reorient {ε : ℝ} (hε : 0 < ε) :
    ∃ K η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → 0 < m →
      ∀ A : Frame m, (∀ i j, |err A i j| ≤ η) → sumDiag A ≤ δ →
      ε ≤ hit (identityFrame m) A →
      ∃ D : Frame m, reference D = reference A ∧ total (mat D - 1) Finset.univ ≤ K := by
  obtain ⟨u,hu,hball⟩ := small_ball (ε/4) (by positivity)
  let W := 8 / (u*ε)
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨v,hv,N,hcross⟩ := finite_cross (W+1) (ε/4) (by positivity)
  let δ := min 1 (min v (1/(W+2)))
  have hd : 0 < δ := by unfold δ; positivity
  have hdv : δ ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hdw : δ * (W+2) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < W+2)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η,K,hη,hA⟩ := Diagonal.Transition.CapOrder.axes ε hε δ hd
  refine ⟨K+W,η,δ,hη,hd,N,?_⟩
  intro m hm hn A hg hdiag hhit
  obtain ⟨D,hD,hK⟩ := hA hn A hg hhit
  have hd' : sumDiag D ≤ δ := by rw [sumDiag,gram_same hD]; exact hdiag
  have hh' : ε ≤ hit (identityFrame m) D := by rw [hit,hD]; exact hhit
  let P := mat D-1
  have ht : total P (closeRows P δ) ≤ W := by
    by_contra! hh
    obtain ⟨I,hI,hlo,hhi⟩ := select_weight (closeRows P δ) (rowLen P) W
      (fun i hi => (Finset.mem_filter.mp hi).2.trans (min_le_left _ _)) hh.le hw.le
    have hrow (i) (hi : i ∈ I) : rowLen P i ≤ δ := (Finset.mem_filter.mp (hI hi)).2
    have hc := hcross hm D I hhi (fun i hi => (hrow i hi).trans hdv) (hd'.trans hdv)
    have hds : diagSum P I ≤ 1 := (diag_sum D I hrow).trans (by
      change sumDiag D + δ * (∑ i ∈ I, rowLen P i) ≤ 1
      linarith only [hd',hdw,mul_le_mul_of_nonneg_left hhi hd.le])
    have hest := shift_estimate P I (by positivity : 0 < ε/4) hu (hball (n:=m))
    have hex : ε/2 ≤ shiftMean (Envelope.erase P I) - ε/4 := by
      unfold P; linarith only [hc,hh']
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hlo hu.le) hex
      (by positivity) (mul_nonneg hu.le (total_nn P I))
    have hid : u*W*(ε/2) = 4 := by unfold W; field_simp; ring
    change u*W*(ε/2) ≤ u*total P I*_ at hmul
    linarith only [hmul,hid,hds,hest]
  exact ⟨D,hD,hK.trans (add_le_add le_rfl ht)⟩

theorem entry_bound (A : Sq n) (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  simpa only [Real.norm_eq_abs] using norm_apply_le_frobenius_norm A i j

/-- Absolute diagonal control for the Frobenius remainder. -/
theorem diagonal_bound (A : Sq n) :
    ∑ i, |A i i| ≤ Real.sqrt n * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),frob_sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => |A i i|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => A i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (by positivity))

theorem diagonal_zero {G D : Matrices} (hb : 0 < b) (hex : Expansion b G D) :
    Tendsto (fun n => ∑ i, |(G n - 1) i i|) atTop (𝓝 0) := by
  let r (n : ℕ) := 2*b / Real.sqrt n
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := hex.2.add hr
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ?_ ht
  filter_upwards [hex.1] with n hn
  have hp : 0 ≤ r n := by unfold r; positivity
  let E := G n - 1 + r n • D n
  have h (i : Fin n) : |(G n - 1) i i| ≤ |E i i| + r n * D n i i := by
    have he : (G n - 1) i i = E i i - r n * D n i i := by
      simp [E]
    rw [he]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (mul_nonneg hp hn.1.diag_nonneg)])
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (diagonal_bound E) (mul_le_of_le_one_right hp hn.2)

theorem mat_pull (T A : Frame n) : mat (A.trans T.symm) = mat T.symm * mat A := by
  unfold mat
  rw [← LinearMap.toMatrix'_comp]
  rfl

theorem pull_gram {g : Density n} {A : Frame n} (T : Frame n) (ha : Matched g A) :
    err (A.trans T.symm) = normalizedCov g T - 1 := by
  have h : (3 : ℝ) • cov g = mat A * (mat A)ᵀ := by rw [← reference_cov,ha]
  rw [err,mat_pull,normalizedCov,h,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem pull_back (T D : Frame n) : (D.trans T).trans T.symm = D := by
  ext x i
  simp

theorem perturb_back (T D : Frame n) : perturb T (D.trans T) = mat D - 1 := by
  rw [perturb,← mat_pull,pull_back]

variable {N : Dims}

/-- Select frames in cube coordinates. Both the occupancy and the Gram
matrix survive the signed column permutation. -/
theorem select_frames {f : Laws} {T : Bases} {D : Matrices} (hb : 0 < b)
    (hex : Expansion b (fun n => normalizedCov (f n) (T n)) D)
    (hN : Goes N) (A : ∀ i, Frame (N i))
    (ha : ∀ᶠ i in atTop, Matched (f (N i)) (A i))
    {ε : ℝ} (hε : 0 < ε) (hh : ∀ᶠ i in atTop, ε ≤ hit (T (N i)) (A i)) :
    ∃ (R : ∀ i, Frame (N i)) (K : ℝ), 0 ≤ K ∧
      (∀ᶠ i in atTop, hit (T (N i)) (A i) = hit (T (N i)) ((R i).trans (T (N i)))) ∧
      (∀ᶠ i in atTop, err (R i) = normalizedCov (f (N i)) (T (N i)) - 1) ∧
      ∀ᶠ i in atTop, total (mat (R i) - 1) Finset.univ ≤ K := by
  classical
  obtain ⟨K,η,δ,hη,hδ,m,hr⟩ := reorient hε
  let F (i : ℕ) := (A i).trans (T (N i)).symm
  let P (i : ℕ) (R : Frame (N i)) :=
    reference R = reference (F i) ∧ total (mat R - 1) Finset.univ ≤ K
  have he : ∀ᶠ i in atTop, err (F i) = normalizedCov (f (N i)) (T (N i)) - 1 :=
    ha.mono fun _ h => pull_gram _ h
  have hp : ∀ᶠ i in atTop, ∃ R, P i R := by
    filter_upwards [he,hh,hN.eventually (eventually_ge_atTop m),
      hN.eventually (eventually_gt_atTop 0),
      hN.eventually ((expansion_small hex hb).1.eventually_le_const hη),
      hN.eventually ((diagonal_zero hb hex).eventually_le_const hδ)]
      with i hi hh' hm hn hnorm hdiag
    apply hr hm hn (F i)
    · intro j l
      rw [hi]
      exact (entry_bound _ j l).trans hnorm
    · rw [sumDiag,hi]; exact hdiag
    · rw [pull_hit] at hh'; exact hh'
  let R (i : ℕ) := if h : ∃ R, P i R then h.choose else F i
  have hR : ∀ᶠ i in atTop, P i (R i) := by
    filter_upwards [hp] with i hi
    simp only [R,dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨i,hi⟩ := hR.exists
  refine ⟨R,K,(total_nn _ _).trans hi.2,?_,?_,hR.mono fun _ h => h.2⟩
  · filter_upwards [hR] with j hj
    rw [pull_hit,pull_hit (T (N j)) ((R j).trans _),pull_back,hit,hit,hj.1]
  · filter_upwards [hR,he] with j hj he'
    exact (gram_same hj.1).trans he'

/-- On small rows the sum of squares is absorbed by the cutoff times
the bounded total. The remaining diagonal error is the Gram error. -/
theorem regular (hN : Goes N) (R : ∀ i, Frame (N i))
    (hd : Tendsto (fun i => sumDiag (R i)) atTop (𝓝 0))
    (hk : ∀ᶠ i in atTop, total (mat (R i) - 1) Finset.univ ≤ K) :
    Regular (N := N) (fun i => mat (R i) - 1) (fun i => small (mat (R i) - 1)) := by
  let P (i : ℕ) := mat (R i) - 1
  have hw : ∀ᶠ i in atTop, total (P i) (small (P i)) ≤ K := by
    filter_upwards [hk] with i hi
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => row_nn _ _)).trans hi
  refine ⟨⟨K,hw⟩,fun δ hδ => ?_,?_⟩
  · filter_upwards [(cutoff_zero hN).eventually_le_const hδ] with i hi j hj
    exact (Finset.mem_filter.mp hj).2.trans hi
  · have ht := hd.add ((cutoff_zero hN).mul_const K)
    rw [zero_mul,add_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => diagSum_nn _ _) ?_ ht
    filter_upwards [hw] with i hi
    exact (diag_sum (R i) (small (P i)) (r := cutoff (N i))
      (fun _ h => (Finset.mem_filter.mp h).2)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by unfold cutoff; positivity)))

end Diagonal.Envelope.Orientation
