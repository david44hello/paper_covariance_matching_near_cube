-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderPerm
public import Diagonal.CapOrderFar
public import Diagonal.CapOrderVariance
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Crossing (avg good_cont avg_mono avg_add avg_mul avg_const)
open Envelope (hit identityFrame rowLen)
def exc (A : Frame n) (I : Finset (Fin n)) (x : V n) := ∑ i ∈ I, excess (mat A i) x

theorem exc_cont (A : Frame n) (I : Finset (Fin n)) : Continuous (exc A I) :=
  continuous_finsetSum _ fun _ _ => excess_cont _

theorem act (A : Frame n) (x : V n) (i : Fin n) : mat A i ⬝ᵥ x = A x i :=
  (LogConcaveEntropy278.Affine.mat_apply A x i).symm

theorem lower_var (A : Frame n) (I : Finset (Fin n)) :
    hit (identityFrame n) A * avg (exc A I)^2 ≤ E₂ (fluct (exc A I) Finset.univ) := by
  let S := A ⁻¹' Q n
  let f := exc A I
  have hf := exc_cont A I
  have hm : MeasurableSet S :=
    (Q_body n).1.measurableSet.preimage A.toContinuousLinearEquiv.continuous.measurable
  have he : hit (identityFrame n) A = ∫ x, S.indicator (cube n) x := by
    rw [Crossing.hit_eq, Crossing.avg]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have h : Crossing.count (Envelope.perturb (identityFrame n) A) Finset.univ x = 0 ↔ x ∈ S := by
      rw [Crossing.no_cross]
      simp [S,Q,Crossing.perturb_act,identityFrame]
    by_cases hx : x ∈ S
    · simp [Crossing.zero,Crossing.flag,h.mpr hx,hx]
    simp [Crossing.zero,Crossing.flag,mt h.mp hx,hx]
  let m := avg f
  let g (x : V n) := (2*m*f x - m^2)*cube n x
  have hi : Integrable g := good_cont (show Continuous (fun x => 2*m*f x - m^2)
    from (continuous_const.mul hf).sub continuous_const)
  have hg : (∫ x, g x) = avg f^2 := by
    change avg (fun x => 2*m*f x-m^2) = m^2
    rw [Crossing.avg_sub (good_cont (show Continuous (fun x => 2*m*f x) from continuous_const.mul hf)) (good_cont continuous_const),
      avg_mul,avg_const]
    unfold m;ring
  have hj := (cube_isLaw n).integrable.indicator hm
  rw [he, ← hg, E₂, Measure.volume_eq_prod, ← integral_prod_mul]
  have hif : Integrable (fun z => fluct f Finset.univ z * pairWt z) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ok.cont (fluct_cont hf _)
  apply integral_mono (Integrable.mul_prod hj hi) hif
  intro z
  have h0 := mul_nonneg ((cube_isLaw n).nonneg z.1) ((cube_isLaw n).nonneg z.2)
  have hmix : Crossing.mix Finset.univ z.1 z.2 = z.2 := by ext; simp [Crossing.mix]
  change S.indicator (cube n) z.1 * g z.2 ≤ fluct f Finset.univ z * pairWt z
  rw [fluct,res,hmix,pairWt]
  by_cases hz : z.1 ∈ S
  · have hz' : f z.1 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [excess,act,max_eq_left (sub_nonpos.mpr (show |A z.1 i| ≤ 1 from hz i))]
    rw [indicator_of_mem hz,hz']
    unfold g
    linarith only [mul_nonneg (sq_nonneg (f z.2-m)) h0]
  rw [indicator_of_notMem hz, zero_mul]
  exact mul_nonneg (sq_nonneg _) h0

theorem dec_sum (A : Frame n) (I : Finset (Fin n)) {η : ℝ} (herr : ∀ i j, |err A i j| ≤ η)
    (hc : I.card * η ≤ 1) (x : V n) (hx : x ∈ Q n) (y : V n) (hy : y ∈ Q n) :
    (∑ j, dec (exc A I) j (x,y)) ≤ 8 * I.card := by
  let D := mat A
  let z (i) := if 1 < D i ⬝ᵥ x then (1:ℝ) else if D i ⬝ᵥ x < -1 then -1 else 0
  have hz (i) : |z i| ≤ 1 := by unfold z; split_ifs <;> norm_num
  have hg (i) (w : V n) :
      excess (D i) x - excess (D i) w ≤ z i * (D i ⬝ᵥ x - D i ⬝ᵥ w) := by
    unfold z excess
    have h1 := le_max_left (0:ℝ) (|D i ⬝ᵥ w|-1)
    have h2 := (le_max_right (0:ℝ) (|D i ⬝ᵥ w|-1))
    rw [sub_le_iff_le_add,max_le_iff]
    have h3 := le_abs_self (D i ⬝ᵥ w)
    have h4 := neg_le_abs (D i ⬝ᵥ w)
    rw [show |D i ⬝ᵥ x| = _ from abs_eq_max_neg]
    split_ifs <;> simp only [sub_le_iff_le_add,max_le_iff] <;> grind
  let c (j) := ∑ i ∈ I, z i * D i j
  have hpt (j) : dec (exc A I) j (x,y) ≤ 4 * c j ^ 2 := by
    let w := Crossing.mix {j} x y
    have he (i) : D i ⬝ᵥ x - D i ⬝ᵥ w = D i j * (x j-y j) := by
      rw [← dotProduct_sub, dotProduct,Finset.sum_eq_single j]
      · simp [w,Crossing.mix]
      · intro k _ hk; simp [w,Crossing.mix,hk]
      · simp
    have hh := Finset.sum_le_sum (s:=I) fun i _ => hg i w
    simp_rw [he,← mul_assoc] at hh
    rw [← Finset.sum_mul, Finset.sum_sub_distrib] at hh
    change (max 0 ((∑ i ∈ I, excess (D i) x) - ∑ i ∈ I, excess (D i) w))^2 ≤ _
    have hb : |x j-y j| ≤ 2 := (abs_sub _ _).trans (by linarith [hx j,hy j])
    have hu := hh.trans (le_abs_self _)
    rw [abs_mul] at hu
    have hbound := max_le (by positivity : (0:ℝ) ≤ |c j| *2) (hu.trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
    exact (pow_le_pow_left₀ (le_max_left _ _) hbound 2).trans_eq (by rw [mul_pow,sq_abs]; ring)
  apply (Finset.sum_le_sum fun j _ => hpt j).trans
  rw [← Finset.mul_sum]
  have he : (∑ j, c j^2) = ∑ i ∈ I, ∑ l ∈ I, z i*z l * (D * Dᵀ) i l := by
    simp only [c,sq,Finset.sum_mul_sum]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 (i l) : z i*z l * (D * Dᵀ) i l ≤ (1:Sq n) i l + η := by
    have h2 : |z i*z l| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hz l)).trans (hz i)
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans ?_
    have h3 := herr i l
    change |(D*Dᵀ) i l - (1:Sq n) i l| ≤ η at h3
    rw [abs_le] at h3 ⊢
    have : 0 ≤ (1:Sq n) i l := by simp [Matrix.one_apply];split <;> norm_num
    constructor <;> linarith
  have h2 (i) (hi : i ∈ I) : (∑ l ∈ I, z i*z l*(D*Dᵀ) i l) ≤ 2 :=
    (Finset.sum_le_sum fun l _ => h1 i l).trans (by
      simp [Finset.sum_add_distrib,Matrix.one_apply,hi];linarith)
  rw [he]
  have h3 := Finset.sum_le_sum h2
  simp only [Finset.sum_const,nsmul_eq_mul] at h3
  linarith only [h3]


theorem gram_same {A B : Frame n} (he : reference B = reference A) : err B = err A := by
  rw [err,err,← reference_cov, ← reference_cov,he]

theorem axes : Axes := by
  intro ε hε r hr
  let δ := min (1/100) (r^2/10)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1/100 := min_le_left _ _
  have hd2 : δ ≤ r^2/10 := min_le_right _ _
  obtain ⟨c,hc,hexc⟩ := excess_bound hd (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (16/(ε*c^2))
  have hNp : 0 < (N:ℝ) := lt_trans (by positivity) hN
  let η := min (δ/4) (1/N)
  have hη : η ≤ δ/4 := min_le_left _ _
  have hηN : N*η ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hNp).mp (min_le_right _ _)
  refine ⟨η,3*N,by unfold η; positivity,?_⟩
  intro m hm A herr hhit
  let far := Finset.univ.filter (fun i => ∀ j, |mat A i j| ≤ 1-4*δ)
  have hfar : far.card < N := by
    by_contra! h
    have hnP : (far.powersetCard N).Nonempty := by
      rw [← Finset.card_pos,Finset.card_powersetCard]; exact Nat.choose_pos h
    obtain ⟨I,hI⟩ := hnP
    obtain ⟨hI,hi⟩ := Finset.mem_powersetCard.mp hI
    have hv := (lower_var A I).trans (variance (exc_cont A I) (dec_sum A I herr (by rwa [hi])))
    rw [hi] at hv
    have hlow : (N:ℝ) * c ≤ avg (exc A I) := by
      unfold exc
      rw [Crossing.avg_sum I (fun i => excess (mat A i))
        (fun i _ => good_cont (excess_cont _))]
      calc
        _ = ∑ _i ∈ I, c := by rw [Finset.sum_const,nsmul_eq_mul,hi]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          apply hexc _ _ (Finset.mem_filter.mp (hI hi)).2
          have hh := herr i i
          rw [err,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_apply] at hh
          exact hh.trans hη
    have ht := (mul_le_mul hhit (pow_le_pow_left₀ (by positivity) hlow 2)
      (sq_nonneg _) (hε.le.trans hhit)).trans hv
    rw [div_lt_iff₀ (by positivity : 0 < ε*c^2)] at hN
    linarith only [ht,mul_lt_mul_of_pos_left hN hNp]
  let near := Finset.univ \ far
  have hnear (i) : ∃ j, i ∈ near → 1-4*δ < |mat A i j| := by
    by_cases h : i ∈ near
    · have h1 : ¬ ∀ j, |mat A i j| ≤ 1-4*δ :=
        fun hh => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      push Not at h1
      exact ⟨h1.choose,fun _ => h1.choose_spec⟩
    exact ⟨i,fun he => (h he).elim⟩
  choose g hg using hnear
  obtain ⟨σ,hσ⟩ := extend_perm near g (by
    intro i hi j hj hij
    have h1 := hg i hi
    have h2 := hg j hj
    rw [hij] at h1
    exact distinct_cols herr (by linarith) i j (g j) (by linarith) (by linarith))
  obtain ⟨B,hB,hdiag⟩ := reorder A σ
  refine ⟨B,hB,?_⟩
  let P := mat B - 1
  have he (i j) : |err B i j| ≤ η := by rw [gram_same hB]; exact herr _ _
  have hs : near ⊆ closeRows P r := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,le_of_sq_le_sq ?_ hr.le⟩
    unfold P
    rw [row_sq,hdiag,hσ i hi]
    linarith [(abs_le.mp (he i i)).2,hg i hi]
  change (∑ i, rowLen P i) ≤ _ + _
  rw [← Finset.sum_add_sum_compl far (rowLen P)]
  refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Real.sqrt_nonneg _))
  have hu := Finset.sum_le_sum (s:=far) fun i _ => row_bdd he (by linarith) i
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  exact hu.trans (by linarith [show (far.card:ℝ) < N from by exact_mod_cast hfar])

end Diagonal.Transition.CapOrder
