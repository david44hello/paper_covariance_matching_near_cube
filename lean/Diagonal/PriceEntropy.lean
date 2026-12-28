-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceVertical
public import Diagonal.Price

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition
open Match Match.Potential PriceSums
variable {n k : ℕ} {f : Density n} {p : Params}

theorem test_diagonal (hf : IsLaw f) (hc : Centered f) (i : Fin n) :
    (∫ x, testEntry i i x * f x) = 3 * cov f i i - 1 := by
  have hi := LogConcaveEntropy278.Affine.integrable_coord_mul
    hf.asLogLaw.law hf.finiteMoments i i
  simp only [testEntry,Matrix.one_apply_eq,sub_mul,mul_assoc (3:ℝ),one_mul]
  rw [integral_sub (hi.const_mul _) hf.integrable,integral_const_mul,
    hf.mass,cov,Matrix.of_apply,show mean f = 0 from hc]
  simp only [sub_zero]

/-- In horizontal coordinates the missing quadratic test equals the exterior
one minus the full signed score, coordinate by coordinate. -/
theorem radial_identity (hf : IsLaw f) (hc : Centered f) (ht : 0 < tv f (cube n)) :
    tv f (cube n) * radialScore f =
      (externalError f).trace - ((3:ℝ) • cov f - 1).trace := by
  let e := tv f (cube n)
  let W := fun i x => testEntry i i x * max (f x - cube n x) 0 -
    testEntry i i x * f x + testEntry i i x * cube n x
  have hi (i : Fin n) : Integrable (W i) :=
    ((int_ext hf i i).sub (int_entry hf i i)).add (int_entry (cube_isLaw n) i i)
  have he (x : V n) : e * (D (curvature x) * omitted f x) = ∑ i, W i x := by
    have h : e * omitted f x = max (cube n x - f x) 0 := mul_div_cancel₀ _ ht.ne'
    rw [mul_left_comm,h,D,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [curvature,sq,W,testEntry,Matrix.one_apply_eq]
    rcases le_total (f x) (cube n x) with h' | h'
    · rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]; ring
    · rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]; ring
  rw [radialScore,omitted_integral hf,← integral_const_mul]
  change (∫ x, e * (D (curvature x) * omitted f x)) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i),Matrix.trace,Matrix.trace,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold W
  rw [integral_add ((int_ext hf i i).sub' (int_entry hf i i)) (int_entry (cube_isLaw n) i i),
    integral_sub (int_ext hf i i) (int_entry hf i i),test_diagonal hf hc,
    test_diagonal (cube_isLaw n) (cube_centered n),cube_cov]
  simp [Matrix.diag_apply,externalError]

theorem lifted_price (hs : p.Slices) (P : Potential f) (h : P.FiberIdentities k)
    (hk : 0 < k) (hm : 0 < P.mass k) (ht : tv (P.horiz k) (cube n) < p.D) :
    (externalError (P.horiz k)).trace - ((3:ℝ) • P.mean2 k - 1).trace ≤
      P.liftGap k + exteriorC p.C p.c * tv (P.horiz k) (cube n) := by
  have he := (p.outside hs h.body h.volume_eq (h.nested.trans_lt ht)).2
  have hl := trace_top_le _ (missing_vertical P hk hm)
  have ht' := trace_gap h.body h.volume_eq
  rw [h.nested] at he
  rw [h.gap P hk] at ht'
  rw [← ext_projection P hk hm,← h.top P,score_diff h.body]
  have ht0 : topBlock (n := n) (score (P.lift k \ Q (n+k)) - score (Q (n+k) \ P.lift k)) =
      topBlock (n := n) (score (P.lift k \ Q (n+k))) - topBlock (n := n) (score (Q (n+k) \ P.lift k)) :=
    rfl
  rw [ht0,Matrix.trace_sub,sub_sub_cancel]
  exact hl.trans (ht'.trans (add_le_add_right he _))

/-- The signed comparison (15), with the very same shell data as in
Theorem 11.1. This holds at each fixed dimension. -/
theorem entropy_price (hs : p.Slices) (hf : IsLaw f) (hc : Centered f)
    (ht : 0 < tv f (cube n)) (hd : tv f (cube n) < p.D) :
    tv f (cube n) * radialScore f - exteriorC p.C p.c * tv f (cube n) ≤ G f := by
  obtain ⟨P⟩ := exists_potential hf
  have he := ext_convergence P hf
  have hl : Tendsto (fun k => (externalError (P.horiz k)).trace) atTop
      (𝓝 (externalError f).trace) :=
    tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp he i) i
  have hr : Tendsto (fun k => ((3:ℝ) • P.mean2 k - 1).trace) atTop
      (𝓝 ((3:ℝ) • cov f - 1).trace) :=
    tendsto_finsetSum _ fun i _ => ((P.mean2_limit hc i i).const_mul 3).sub_const ((1:Mat n) i i)
  rw [radial_identity hf hc ht,sub_le_iff_le_add]
  refine le_of_tendsto_of_tendsto (hl.sub hr)
    ((P.gap_limit hc).add (P.tv_limit.const_mul _)) ?_
  filter_upwards [geometry P,eventually_gt_atTop 0,P.mass_limit.eventually_const_lt P.pos,
    P.tv_limit.eventually_lt_const hd] with k h hk hm ht'
  exact lifted_price hs P h hk hm ht'

theorem eventual_entropy_price (hs : p.Slices) {b : ℝ} {g : Family} {A : Basis}
    (hg : Regime g b) (ha : Near g A) :
    ∀ᶠ n in atTop, eta (reframe g A) n * radialScore (reframe g A n) -
      exteriorC p.C p.c * eta (reframe g A) n ≤ G (reframe g A n) := by
  obtain ⟨hsmall,hf⟩ := near_law hg ha
  filter_upwards [hg.1,hf,hsmall.2.eventually_lt_const p.posD] with n hn hf' ht
  exact entropy_price hs hf'.1 (map_centered (A n) hn.1 hn.2.1) hf'.2 ht

end Diagonal.Transition
