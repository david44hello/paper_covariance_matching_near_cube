-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimTilt
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real

/-- A Lebesgue density. No continuity at the endpoints is required. -/
structure Law (p : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  mass : (∫ x, p x) = 1
  off : ∀ x ∉ I, p x = 0
  lc : ConcaveOn ℝ {x | 0 < p x} (fun x => log (p x))

variable {p : ℝ → ℝ}

lemma Law.int (hp : Law p) : Integrable p :=
  Integrable.of_integral_ne_zero (by rw [hp.mass]; norm_num)

lemma Law.second_int (hp : Law p) : Integrable (fun x => x^2 * p x) := by
  refine hp.int.mono' ((continuous_id.pow 2).aestronglyMeasurable.mul hp.int.aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ I
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp.nn x)]
    exact mul_le_of_le_one_left (hp.nn _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
  simp [hp.off x hx]

lemma Law.mean_lt (hp : Law p) : |∫ x, x * p x| < 1 := by
  have hi := Scalar.integrable_firstMoment hp.int hp.second_int
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  have hnn : ∀ᵐ x : ℝ, 0 ≤ p x - |x * p x| := by
    filter_upwards with x
    by_cases hx : x ∈ I
    · rw [abs_mul, abs_of_nonneg (hp.nn x)]
      exact sub_nonneg.mpr (mul_le_of_le_one_left (hp.nn _) (abs_le.mpr hx))
    simp [hp.off x hx]
  have h : 0 ≤ ∫ x, p x - |x * p x| := integral_nonneg_of_ae hnn
  have he : (∫ x, p x - |x * p x|) ≠ 0 := by
    intro hz
    have hz' := (integral_eq_zero_iff_of_nonneg_ae hnn (hp.int.sub hi.abs)).mp hz
    have hzero : p =ᵐ[volume] 0 := by
      filter_upwards [hz', volume.ae_ne (1:ℝ), volume.ae_ne (-1:ℝ)] with x hx hx1 hx2
      change p x - |x * p x| = 0 at hx
      rw [abs_mul, abs_of_nonneg (hp.nn x), ← one_sub_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr fun h =>
        (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.symm |>.elim hx1 hx2)
    have hh := integral_congr_ae hzero
    simp [hp.mass] at hh
  have hlt := h.lt_of_ne (Ne.symm he)
  rw [integral_sub hp.int hi.abs, hp.mass] at hlt
  exact sub_pos.mp hlt


lemma Law.level (hp : Law p) (s c : ℝ) :
    Convex ℝ {x | 0 < p x ∧ c+s*x ≤ log (p x)} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hp.lc.1 hx.1 hy.1 ha hb hab, ?_⟩
  refine le_trans ?_ (hp.lc.2 hx.1 hy.1 ha hb hab)
  simp only [smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
    congrArg (fun u => u*c) hab]

structure Crossing (p g : ℝ → ℝ) (a b : ℝ) : Prop where
  le : a ≤ b
  inside : ∀ᵐ x, x ∈ Icc a b → 0 ≤ p x - g x
  outside : ∀ᵐ x, x ∉ Icc a b → p x - g x ≤ 0

lemma Law.crossing (hp : Law p) (t : ℝ) : ∃ a b, Crossing p (tilt t) a b := by
  let S := {x | 0 < p x ∧ -log (M t)+t*x ≤ log (p x)}
  have hsub : S ⊆ I := by
    intro x hx
    by_contra h
    exact hx.1.ne' (hp.off _ h)
  have hlog (x : ℝ) (hx : x ∈ I) : 0 < tilt t x ∧ log (tilt t x) = -log (M t)+t*x := by
    rw [tilt_on t hx, log_div (exp_pos _).ne' (M_pos t).ne', log_exp]
    exact ⟨div_pos (exp_pos _) (M_pos t), by ring⟩
  have hout : ∀ x ∉ S, p x - tilt t x ≤ 0 := by
    intro x hx
    by_cases hi : x ∈ I
    · obtain ⟨hn,he⟩ := hlog x hi
      apply sub_nonpos.mpr
      by_contra! h
      exact hx ⟨hn.trans h, he ▸ log_le_log hn h.le⟩
    simp [hp.off _ hi, tilt_off _ hi]
  by_cases hs : S.Nonempty
  · have hc : Convex ℝ S := hp.level _ _
    have hk := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
    let a := sInf (closure S)
    let b := sSup (closure S)
    have he : closure S = Icc a b := eq_Icc_of_connected_compact
      (hc.closure.isConnected hs.closure) hk
    have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ frontier S :=
      ae_iff.mpr (by simpa using hc.addHaar_frontier (volume : Measure ℝ))
    refine ⟨a,b,nonempty_Icc.mp (he ▸ hs.closure), ?_, ?_⟩
    · filter_upwards [hn] with x hx
      intro hi
      rw [← he] at hi
      have h : x ∈ S := interior_subset (Classical.byContradiction fun h => hx ⟨hi,h⟩)
      obtain ⟨ht,he'⟩ := hlog x (hsub h)
      apply sub_nonneg.mpr
      rw [← log_le_log_iff ht h.1, he']
      exact h.2
    · filter_upwards with x
      rw [← he]
      exact fun h => hout _ (fun hx => h (subset_closure hx))
  refine ⟨0,0,le_rfl,?_, Eventually.of_forall (fun x _ => hout x (fun h => hs ⟨_,h⟩))⟩
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  simp [hx]

/-- The equality criterion includes the possibly asymmetric, nonzero tilt. -/
lemma Law.compare (hp : Law p) {t : ℝ}
    (h : (∫ x, x * p x) = ∫ x, x * tilt t x) :
    (∫ x, x^2 * p x) ≤ (∫ x, x^2 * tilt t x) ∧
    ((∫ x, x^2 * p x) = (∫ x, x^2 * tilt t x) ↔ p =ᵐ[volume] tilt t) := by
  obtain ⟨a,b,hc⟩ := hp.crossing t
  exact Scalar.secondMoment_le_and_eq_iff_of_interval_ae hc.le hp.int (tilt_int t)
    hp.second_int (tilt_second_int t) (hp.mass.trans (tilt_mass t).symm) h hc.inside hc.outside

lemma Law.match_tilt (hp : Law p) : ∃ t, (∫ x, x * p x) = ∫ x, x * tilt t x := by
  obtain ⟨t,h⟩ := match_mean _ hp.mean_lt
  exact ⟨t, by rw [tilt_mean,h,mul_div_cancel_right₀ _ (M_pos t).ne']⟩

theorem Law.variance (hp : Law p) :
    3 * (∫ x, x^2 * p x) ≤ 1 + 2 * (∫ x, x * p x)^2 := by
  obtain ⟨t,ht⟩ := hp.match_tilt
  have h := (hp.compare ht).1
  rw [ht]
  linarith only [h,tilt_variance t]


theorem Law.maximal_iff (hp : Law p) :
    (∫ x, x^2 * p x) - (∫ x, x * p x)^2 = 1/3 ↔ p =ᵐ[volume] tilt 0 := by
  have h₁ : (∫ x, x * tilt 0 x) = 0 := by
    rw [tilt_mean, L, I, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    simp [integral_id]
  have h₂ : (∫ x, x^2 * tilt 0 x) = 1/3 := by
    rw [tilt_second, R, M, I]
    simp only [zero_mul, exp_zero, mul_one, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    rw [integral_pow]
    norm_num
  constructor
  · intro h
    have hm : (∫ x, x * p x) = 0 := by nlinarith [hp.variance]
    exact (hp.compare (hm.trans h₁.symm)).2.mp (by rw [hm] at h; linarith)
  intro he
  have h (φ : ℝ → ℝ) : (∫ x, φ x * p x) = ∫ x, φ x * tilt 0 x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [h (fun x => x^2), h (fun x => x), h₁, h₂]
  norm_num

end Diagonal.OneDim
