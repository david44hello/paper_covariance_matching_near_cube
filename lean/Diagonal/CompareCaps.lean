-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompareCapsFrame
public import Diagonal.CompareCapsRank
public import Diagonal.CrossingZeroExample
public import Diagonal.CapCuts
public import Diagonal.Criterion

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Transition
namespace CompareCaps

open LogConcaveEntropy278.Affine (transform)
variable {a t : ℕ → ℝ} {F G f g : Family} {A U : Basis} {b : ℝ} {u : ∀ n, V n}

theorem scale_pos (ha : small a) : ∀ᶠ n in atTop, 0 < scale n (a n) := by
  filter_upwards [ha.1,eventually_gt_atTop 0] with n hp hn
  rw [CapScale.scale_eq]
  exact mul_pos (by positivity) (entropy_pos hp)

theorem negligible (ha : small a) :
    Tendsto (fun n => a n / scale n (a n)) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (CapScale.log_inv_atTop ha)).div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [ha.1,eventually_gt_atTop 0] with n hp hn
  change 1 / Real.log (1 / a n) / Real.sqrt n = _
  have hx := hp.1
  have hl := Real.log_pos (one_lt_one_div hp.1 hp.2)
  rw [scale]
  field_simp

theorem normalized_bound {n : ℕ} {p : ℝ} {v w : Density n}
    (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1)
    (hv : IsLaw v) (hw : IsLaw w) (ht : tv v (cube n) = p) (hs : tv w (cube n) = p)
    (hc : ‖(3:ℝ) • cov w - 1‖ ≤ 1/2) :
    |(ec v - ec w) / scale n p| ≤ 4 * (p / scale n p) + 256 * ‖W v p - W w p‖ := by
  have he := entropy_pos hp
  have hb : 0 < scale n p := by rw [CapScale.scale_eq]; positivity
  have hM : ‖(3:ℝ) • cov v - (3:ℝ) • cov w‖ =
      2 * entropyScale p * ‖W v p - W w p‖ := by
    rw [← Real.norm_of_nonneg (show 0 ≤ 2 * entropyScale p by positivity), ← norm_smul,
      smul_sub, W_scale hp, W_scale hp, sub_sub_sub_cancel_left, norm_sub_rev]
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine (ec_bound hn hv hw hc).trans_eq ?_
  rw [ht,hs,hM,add_mul,mul_assoc (4:ℝ),div_mul_cancel₀ _ hb.ne',CapScale.scale_eq]
  ring

/-- Both covariance deficits saturate in the same direction. Their
difference, measured before multiplying by the transition scale, vanishes. -/
theorem relative_escape (ha : small a) (hf : InCubeFrame F a) (hg : InCubeFrame G a)
    (hu : ratio (fun n => 1 - 3 * projVar (F n) (axis n)) (fun n => 2 * entropyScale (a n)))
    (hv : ratio (fun n => 1 - 3 * projVar (G n) (axis n)) (fun n => 2 * entropyScale (a n))) :
    Tendsto (fun n => (ec (F n) - ec (G n)) / scale n (a n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => ‖W (F n) (a n) - W (G n) (a n)‖) atTop (𝓝 0) := by
    have h := (rank_one ha hf hu).add (rank_one ha hg hv)
    rw [zero_add] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le
      (W (F n) (a n) - vecMulVec (axis n) (axis n))
      (W (G n) (a n) - vecMulVec (axis n) (axis n))
  have h := ((negligible ha).const_mul 4).add (hm.const_mul 256)
  rw [mul_zero,mul_zero,zero_add] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [ha.1,hf,hg,cov_small ha hg,eventually_gt_atTop 0] with n hp hx hy hc hn
  exact normalized_bound hn hp hx.1 hy.1 hx.2.2 hy.2.2 hc

def aligned (F : Family) (u : ∀ n, V n) : Family :=
  fun n => transform (reflect (u n)) 0 (F n)

theorem compare_raw (hf : Regime f b) (ha : Near f A)
    (hs : ∀ᶠ n in atTop, Signed (u n)) (hm : moderate (fun n => d (f n)))
    (hl : diagonalLoss (reframe f A) u) (h : TwoCapFamily (eta (reframe f A)) t U g) :
    Tendsto (fun n => (ec (f n) - ec (g n)) / scale n (eta (reframe f A) n))
      atTop (𝓝 0) := by
  let q := eta (reframe f A)
  have hq : small q := (near_law hf ha).1
  have hmod : moderate q := CapScale.moderate_of_ratio (small_d hf) hm ha
  have hF : InCubeFrame (aligned (reframe f A) u) q := by
    filter_upwards [hf.1] with n hn
    have h1 := Match.map_law (A n) hn.1
    have h2 := Match.map_centered (A n) hn.1 hn.2.1
    refine ⟨Match.map_law _ h1, Match.map_centered _ h1 h2, ?_⟩
    simpa only [aligned,q,eta,reflect_cube] using Match.map_tv (reflect (u n)) (reframe f A n) (cube n)
  have hproj : ratio (fun n => 1 - 3 * projVar (aligned (reframe f A) u n) (axis n))
      (fun n => 2 * entropyScale (q n)) := by
    unfold diagonalLoss ratio at hl
    refine hl.congr' ?_
    filter_upwards [hs,hf.1] with n hu hn
    have hr : IsLaw (reframe f A n) := Match.map_law (A n) hn.1
    rw [aligned,reflect_proj hr hu]
  refine (relative_escape hq hF (model_frame h) hproj (model_loss hq hmod h)).congr' ?_
  filter_upwards [hf.1,h] with n hn hg
  have hr : IsLaw (reframe f A n) := Match.map_law (A n) hn.1
  rw [aligned,ec_map hr,reframe,ec_map hn.1,hg.2.2.2.2,linear_image_density,
    ec_map (caps_body n hg.1).1.isLaw]
  rfl

theorem scale_ratio {x y : ℕ → ℝ} (hy : small y) (hr : ratio x y) :
    Tendsto (fun n => scale n (x n) / scale n (y n)) atTop (𝓝 1) := by
  have h := CapScale.entropyScale_ratio hy hr
  unfold ratio at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [CapScale.scale_eq,CapScale.scale_eq,mul_div_mul_left _ _ (by positivity : Real.sqrt n ≠ 0)]

/-- At the endpoint the two costs have different denominators. Transfer the
cap attainment to the common scale first, then to the original law's scale. -/
theorem normalized_limit (hf : Regime f b) (ha : ratio a (fun n => d (f n)))
    (hm : moderate a) (h : TwoCapFamily a t U g)
    (he : Tendsto (fun n => (ec (f n) - ec (g n)) / scale n (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => leastEscape f b n - leastEscape g b n) atTop (𝓝 0) := by
  have hq := CapScale.small_of_ratio (small_d hf) ha
  have ht := CapScale.scale_of_ratio (small_d hf) hf.2.2 ha
  by_cases hb : b = 0
  · subst b
    obtain ⟨hg,_,hatt⟩ := Crossing.zero_attainment hq hm ht h
    have hd := (CapOrder.sharpness_unconditional a t U g hq h).1
    have hG : Tendsto (fun n => ec (g n) / scale n (a n)) atTop (𝓝 (bound 0)) := by
      unfold attains leastEscape cost at hatt
      simp only [ite_true] at hatt
      have hu := hatt.mul (scale_ratio hq hd)
      rw [mul_one] at hu
      refine hu.congr' ?_
      filter_upwards [positive_scale hg] with n hn
      exact div_mul_div_cancel₀ hn.ne'
    have hF : attains 0 (leastEscape f 0) := by
      have hu := (he.add hG).mul (scale_ratio (small_d hf) ha)
      rw [zero_add,mul_one] at hu
      refine hu.congr' ?_
      filter_upwards [scale_pos hq] with n hn
      simp only [leastEscape,cost,ite_true,← add_div,sub_add_cancel]
      exact div_mul_div_cancel₀ hn.ne'
    unfold attains at hF hatt
    simpa only [sub_self] using hF.sub hatt
  have hu := he.mul ht
  rw [zero_mul] at hu
  refine hu.congr' ?_
  filter_upwards [scale_pos hq] with n hn
  simp only [leastEscape,cost,ite_eq_right hb,div_mul_cancel₀ _ hn.ne']

end CompareCaps

/-- Sufficiency in Proposition 15.2, comparing the least escapes with
the same cap mass as the error in the chosen coordinates. -/
theorem compare_caps : CompareCaps := by
  intro f b _ hf A ha u hs hm hl
  obtain ⟨t,U,g,h⟩ := make_family (near_law hf ha).1
  exact ⟨t,U,g,h,CompareCaps.normalized_limit hf ha
    (CapScale.moderate_of_ratio (small_d hf) hm ha) h
    (CompareCaps.compare_raw hf ha hs hm hl h)⟩

end Diagonal.Transition
