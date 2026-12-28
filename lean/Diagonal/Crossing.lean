-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderAxes
public import Diagonal.CapOrderScalar
public import Diagonal.CrossingCompare
public import Diagonal.CrossingRates
public import Diagonal.CrossingCompact

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
variable {a t : ℕ → ℝ} {A : Basis} {f : Family} {b : ℝ}

theorem optimal_survival (ha : Transition.small a) (h : TwoCapFamily a t A f)
    (hb : 0 < b) (hr : Rates (Entries.r a t) (Entries.q a t) b)
    (hsb : SmallBall) (hx : Axes) :
    Tendsto (fun n => bestSurvival (f n)) atTop (𝓝 (Phi b)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := identity_survival ha h hb hr
  filter_upwards [(cap_law h).2, hit_upper hb ha h hr hsb hx (ε/3) (by positivity),
    (cost_zero ha h).eventually_lt_const (by positivity : (0:ℝ)<ε/3),
    ht.eventually (lt_mem_nhds (sub_lt_self (Phi b) hε))] with n hn hu hc hl
  have hle := survival_le_best hn.1 _ (ident_orth n)
  have hhi : bestSurvival (f n) ≤ Phi b + ε/3 + ε/3 := by
    let := orth_nonempty hn.1 hn.2.1
    apply ciSup_le
    intro O
    have hh := (abs_le.mp (survival_hit hn.1 hn.2.1 (A n) O.val O.property)).2
    linarith only [hh,hu _ O.property,hc]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Passing from the two covariance rates to all four conclusions at once. -/
theorem overlap_of_rates (hR : ∀ {a t A f b}, Transition.small a → 0 < b →
    Tendsto (fun n => scale n (a n)) atTop (𝓝 b) → TwoCapFamily a t A f →
    Rates (Entries.r a t) (Entries.q a t) b) (hsb : SmallBall) (hx : Axes) : OverlapClaim := by
  intro a t A f b ha hb hs h
  have hr := hR ha hb hs h
  have hbest := optimal_survival ha h hb hr hsb hx
  have hi := identity_survival ha h hb hr
  have he := (cap_law h).2.mono fun n hn => hn.2.2
  refine ⟨hbest, ?_, ?_,he⟩
  · have hG := (Real.continuous_exp.tendsto _).comp ((gap_zero ha h).div_const 2)
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).min hG).mul hbest
    rw [zero_div,Real.exp_zero,min_self,one_mul] at ht
    exact ht.congr' (he.mono fun _ hh => hh.symm)
  · have hid (n : ℕ) : ⇑(ident n) = id := rfl
    simpa only [survival,hid,Set.image_id] using hi

/-- Proposition 14.1 using only the exceptional-row estimate of §13.
The leading covariance rate follows directly from the scalar log-tail estimate. -/
theorem overlap_of_axes (hx : CapOrder.Axes) : OverlapClaim :=
  overlap_of_rates leading_rates CapOrder.small_ball hx

/-- Proposition 14.1. The scalar rate and the exceptional-row estimate
are both proved for the cap family, so the paper's hypotheses suffice. -/
theorem proposition_14_1 : OverlapClaim := overlap_of_axes CapOrder.axes

/-- Alternate derivation using the two-coordinate density calculation in §13. -/
theorem overlap_of_three (hc : Curvature) (hsb : SmallBall) (hx : Axes) : OverlapClaim :=
  overlap_of_rates (fun ha hb hs h =>
    ⟨(Entries.rates hc ha hb hs h).1,(Entries.rates hc ha hb hs h).2⟩) hsb hx

/-- Interface for callers also using the §13 curvature estimate. -/
theorem overlap (hc : CapOrder.Curvature) (hx : CapOrder.Axes) : OverlapClaim :=
  overlap_of_three hc CapOrder.small_ball hx


/-- The identity frame alone has both predicted limits without any
additional hypotheses. The matched optima are consequently bounded below. -/
theorem identity_frame (ha : Transition.small a) (hb : 0 < b)
    (hs : Tendsto (fun n => scale n (a n)) atTop (𝓝 b)) (h : TwoCapFamily a t A f) :
    Tendsto (fun n => ∫ x in Q n, f n x) atTop (𝓝 (Phi b)) ∧
    Tendsto (fun n => 1 - tv (f n) (cube n)) atTop (𝓝 (Phi b)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Phi b - ε ≤ bestSurvival (f n) ∧
      Phi b - ε ≤ 1 - dc (f n)) := by
  have hi := identity_survival ha h hb (leading_rates ha hb hs h)
  have hid (n : ℕ) : ⇑(ident n) = id := rfl
  have href (n : ℕ) : reference (ident n) = cube n := by
    rw [reference,hid,Set.image_id]; rfl
  have hav : Tendsto (fun n => 1 - tv (f n) (cube n)) atTop (𝓝 (Phi b)) := by
    have hG := (Real.continuous_exp.tendsto _).comp ((gap_zero ha h).div_const 2)
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).min hG).mul hi
    rw [zero_div,Real.exp_zero,min_self,one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [(cap_law h).1,(cap_law h).2] with n hn hl
    obtain ⟨S,hS,hf⟩ := hn
    have hI := hl.2.1
    simp only [Function.comp_apply]
    rw [hf] at hI ⊢
    rw [← href n]
    exact (overlap_one hS.1 hI _ (ident_orth n)).symm
  refine ⟨by simpa only [survival,hid,Set.image_id] using hi,hav,fun ε hε => ?_⟩
  filter_upwards [(cap_law h).2,hi.eventually_const_lt (sub_lt_self _ hε),
    hav.eventually_const_lt (sub_lt_self _ hε)] with n hn h1 h2
  refine ⟨h1.le.trans (survival_le_best hn.1 _ (ident_orth n)), h2.le.trans ?_⟩
  have hm := (matched_iff hn.2.1 _).mpr (ident_orth n)
  have hh : dc (f n) ≤ tv (f n) (reference (ident n)) :=
    ciInf_le (f := fun B : {B : Frame n // Matched (f n) B} => tv (f n) (reference B.val))
      ⟨0,by rintro _ ⟨B,rfl⟩; exact tv_nonneg _ _⟩ ⟨ident n,hm⟩
  rw [href] at hh
  linarith only [hh]



/-- Finite-order error for the small-crossing formula, before taking either
limit. The sum accounts for the factorial moments through the first omitted
order. The last term bounds both series remainders. -/
theorem crossing_error (P : Sq n) (I : Finset (Fin n)) {K : ℝ} (hK : total P I ≤ K) (m : ℕ) :
    |avg (zero P I) - shiftMean (Envelope.erase P I)| ≤
      (∑ j ∈ Finset.range (m+2),
        (1 / (j.factorial : ℝ)) * (budget j K (diagSum P I) (squares P I) * C j)) +
      (1/2 : ℝ)^(m+1) * (4 * Real.exp ((2*K)^2/2)) := by
  let e := fun j => budget j K (diagSum P I) (squares P I) * C j
  have h (j : ℕ) : |fac P I j - mom P I j| ≤ e j := factorial_error _ _ j hK
  have hpoly :
      |partialSum (m+1) (fac P I) - partialSum (m+1) (mom P I)| ≤
        ∑ j ∈ Finset.range (m+1), (1 / (j.factorial : ℝ)) * e j := by
    rw [partialSum,partialSum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub,abs_mul,coeff,abs_div,abs_pow,abs_neg,abs_one,one_pow,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h j) (by positivity)
  have hn := mul_le_mul_of_nonneg_left (abs_le.mp (h (m+1))).2
    (show (0:ℝ) ≤ 1 / ((m+1).factorial:ℝ) by positivity)
  obtain ⟨hex,hm⟩ := exp_approx P I (m+1) hK
  rw [abs_sub_comm] at hex
  have hi := bonferroni P I m
  rw [Finset.sum_range_succ]
  refine (abs_sub_le _ (partialSum (m+1) (fac P I)) _).trans ?_
  have htri := abs_sub_le (partialSum (m+1) (fac P I)) (partialSum (m+1) (mom P I))
    (shiftMean (Envelope.erase P I))
  unfold e at hn hpoly
  linarith only [hn,hpoly,hex,hm,hi,htri]


/-- The set-integral version of the small-crossing formula. Rows are taken
from the perturbation P of the identity. All retained coordinates are tested
simultaneously, with the diagonal removed only in the exponential. -/
theorem transition_formula {N : Dims} (P : ∀ m, Sq (N m))
    (I : ∀ m, Finset (Fin (N m))) (hr : Regular (N := N) P I) :
    Tendsto (fun m =>
      (∫ x in {x : V (N m) | ∀ i ∈ I m, |x i + P m i ⬝ᵥ x| ≤ 1}, cube (N m) x) -
      ∫ x, Real.exp (-(∑ i ∈ I m, |off (P m) i ⬝ᵥ x|)/2) * cube (N m) x)
      atTop (𝓝 0) := by
  refine (transition_zero hr).congr (fun m => ?_)
  let S := {x : V (N m) | ∀ i ∈ I m, |x i + P m i ⬝ᵥ x| ≤ 1}
  have hm : MeasurableSet S := by
    unfold S
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (by unfold dotProduct; fun_prop) measurable_const
  rw [← integral_indicator hm,shift_eq,avg,avg]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he : count (P m) (I m) x = 0 ↔ x ∈ S := no_cross _ _ _
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      simp [zero,flag,he.mpr hx]
    rw [indicator_of_notMem hx]
    simp [zero,flag,mt he.mp hx]
  · have he (x : V (N m)) : intensity (P m) (I m) x =
        (∑ i ∈ I m, |off (P m) i ⬝ᵥ x|)/2 := by
      rw [Finset.sum_div]
      exact Finset.sum_attach (I m) (fun i => L (P m) i x)
    simp only [he,neg_div]

end Diagonal.Transition.Crossing
