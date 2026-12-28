-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeProfile
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! An elementary rough tail bound, before applying the sharp secant. On
doubling the argument beyond 3 the density drops by a factor at least 16. -/

structure RealLaw (g : ℝ → ℝ) (p : ℝ) : Prop where
  nn : ∀ t, 0 ≤ g t
  norm : (∫ t, g t) = 1
  tail : (∫ t in outer, g t) = p
  logconc : ConcaveOn ℝ {t | 0 < g t} (fun t => Real.log (g t))

variable {g : ℝ → ℝ} {p : ℝ}

theorem RealLaw.reflect (h : RealLaw g p) : RealLaw (fun t => g (-t)) p := by
  refine ⟨fun t => h.nn _, (integral_neg_eq_self g volume).trans h.norm, ?_, ?_⟩
  · rw [← integral_indicator measurable_outer, ← h.tail, ← integral_indicator measurable_outer,
      ← integral_neg_eq_self (outer.indicator g) volume]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 1 < |x| <;> simp [outer, indicator, hx]
  · have he (x y a b : ℝ) : -(a • x + b • y) = a • (-x) + b • (-y) := by simp; ring
    constructor
    · intro x hx y hy a b ha hb hab
      change 0 < g (-(a • x + b • y))
      rw [he]
      exact h.logconc.1 (show 0 < g (-x) from hx) (show 0 < g (-y) from hy) ha hb hab
    intro x hx y hy a b ha hb hab
    simp only [he]
    exact h.logconc.2 (show 0 < g (-x) from hx) (show 0 < g (-y) from hy) ha hb hab

theorem RealLaw.int (h : RealLaw g p) : Integrable g :=
  Integrable.of_integral_ne_zero (h.norm.trans_ne one_ne_zero)

theorem RealLaw.high (h : RealLaw g p) (hp : p ≤ 1 / 128) :
    ∃ s ∈ Icc (-1 : ℝ) 1, 1/4 ≤ g s := by
  have he : outerᶜ = Icc (-1 : ℝ) 1 := by ext x; simp [outer, abs_le]
  have h1 := integral_add_compl measurable_outer h.int
  rw [h.norm, h.tail, he] at h1
  by_contra! hn
  have h2 : (∫ t in Icc (-1 : ℝ) 1, g t) ≤ ∫ _t in Icc (-1 : ℝ) 1, (1:ℝ)/4 := by
    apply integral_mono_ae h.int.integrableOn (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (hn x hx).le
  rw [setIntegral_const] at h2
  norm_num [Real.volume_real_Icc] at h2
  linarith

theorem RealLaw.low (h : RealLaw g p) (hp : p ≤ 1 / 128) :
    ∃ y ∈ Ioo (1 : ℝ) 2, g y ≤ 1 / 64 := by
  have hs : Ioo (1:ℝ) 2 ⊆ outer := fun y hy => lt_of_lt_of_le hy.1 (le_abs_self _)
  have hl := setIntegral_mono_set h.int.integrableOn (Eventually.of_forall h.nn)
    (Eventually.of_forall hs)
  rw [h.tail] at hl
  by_contra! hn
  have h1 : (∫ _ : ℝ in Ioo 1 2, (1:ℝ)/64) ≤ ∫ t in Ioo (1:ℝ) 2, g t := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => by norm_num)) h.int.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (hn y hy).le
  rw [setIntegral_const] at h1
  norm_num [Real.volume_real_Ioo] at h1
  linarith

theorem RealLaw.drop (h : RealLaw g p) (hp : p ≤ 1 / 128) {x : ℝ} (hx : 6 < x) :
    16 * g x ≤ g (x / 2) := by
  rcases (h.nn x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact h.nn _
  obtain ⟨s, hs, hgs⟩ := h.high hp
  obtain ⟨y, hy, hgy⟩ := h.low hp
  have hsy : s < y := hs.2.trans_lt hy.1
  have hym : y < x / 2 := by linarith [hy.2]
  have hmx : x / 2 < x := by linarith
  have hgs' : 0 < g s := by linarith
  have hgy' : 0 < g y := h.logconc.1.ordConnected.out
    (show s ∈ {t | 0 < g t} from hgs') (show x ∈ {t | 0 < g t} from h0)
      (show y ∈ Icc s x from ⟨hsy.le, (hym.trans hmx).le⟩)
  have hgm : 0 < g (x/2) := h.logconc.1.ordConnected.out
    (show s ∈ {t | 0 < g t} from hgs') (show x ∈ {t | 0 < g t} from h0)
      (show x/2 ∈ Icc s x from ⟨(hsy.trans hym).le, hmx.le⟩)
  have h1 := h.logconc.slope_anti_adjacent (show s ∈ {t | 0 < g t} from hgs')
    (show x/2 ∈ {t | 0 < g t} from hgm) hsy hym
  have h2 := h.logconc.slope_anti_adjacent (show y ∈ {t | 0 < g t} from hgy')
    (show x ∈ {t | 0 < g t} from h0) hym hmx
  have h3 := (div_le_div_iff₀ (sub_pos.mpr hmx) (sub_pos.mpr hsy)).mp (h2.trans h1)
  have h4 : Real.log (g y) - Real.log (g s) ≤ -Real.log 16 := by
    have hh := Real.log_le_log (show 0 < 16 * g y by positivity)
      (show 16 * g y ≤ g s by linarith)
    rw [Real.log_mul (by norm_num) hgy'.ne'] at hh
    linarith
  apply (Real.log_le_log_iff (by positivity) hgm).mp
  rw [Real.log_mul (by norm_num) h0.ne']
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hsy)
  have hd : y-s ≤ x - x/2 := by linarith [hy.2, hs.1]
  linarith only [h3, mul_le_mul_of_nonneg_right h4 (sub_pos.mpr hmx).le,
    mul_le_mul_of_nonneg_left hd (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))]

theorem RealLaw.rough (h : RealLaw g p) (hp : p ≤ 1 / 128)
    (hvar : (∫ t, t ^ 2 * g t) = 1 / 3) :
    (∫ t in outer, t ^ 2 * g t) ≤ 72 * p := by
  let z := outer.indicator (fun t => t ^ 2 * g t)
  have hz : Integrable z := (Integrable.of_integral_ne_zero
    (hvar.trans_ne (by norm_num))).indicator measurable_outer
  have hn (x : ℝ) : 0 ≤ z x := indicator_nonneg (fun y _ =>
    mul_nonneg (sq_nonneg _) (h.nn y)) x
  have hpt (x : ℝ) : z x ≤ 36 * outer.indicator g x + 1/4 * z (x/2) := by
    by_cases hx : x ∈ outer
    · change outer.indicator _ x ≤ _
      rw [indicator_of_mem hx, indicator_of_mem hx]
      by_cases h6 : |x| ≤ 6
      · have hle : x ^ 2 ≤ 36 := by nlinarith [sq_abs x, abs_nonneg x]
        exact (mul_le_mul_of_nonneg_right hle (h.nn _)).trans
          (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hn _)))
      have hx' : x / 2 ∈ outer := by
        change 1 < |x / 2|
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith
      have hh : 16 * g x ≤ g (x/2) := by
        rcases lt_abs.mp (lt_of_not_ge h6) with ht | ht
        · exact h.drop hp ht
        simpa [neg_div] using h.reflect.drop hp ht
      unfold z
      rw [indicator_of_mem hx']
      linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x), h.nn x]
    have hx0 : z x = 0 := indicator_of_notMem hx _
    rw [hx0, indicator_of_notMem hx, mul_zero, zero_add]
    exact mul_nonneg (by norm_num) (hn _)
  have h1 := (h.int.indicator measurable_outer).const_mul 36
  have h2 := (hz.comp_div (by norm_num : (2:ℝ) ≠ 0)).const_mul (1/4)
  have hi := integral_mono hz (h1.add h2) hpt
  simp only [Pi.add_apply] at hi
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    Measure.integral_comp_div, integral_indicator (f := g) measurable_outer, h.tail,
    abs_of_pos (by norm_num : (0:ℝ) < 2), smul_eq_mul] at hi
  rw [← integral_indicator measurable_outer]
  change (∫ t, z t) ≤ _
  linarith only [hi]

end Escape
end Diagonal
