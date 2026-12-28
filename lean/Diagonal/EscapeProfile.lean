-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeEntropy
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! The one-dimensional logarithmic secant. No tail decay is assumed.
The interior lower bound is used only at the two points ±(1-B p). -/

def outer : Set ℝ := {t | 1 < |t|}
theorem measurable_outer : MeasurableSet outer :=
  measurableSet_lt measurable_const measurable_id.abs

def width (B : ℝ) := 2 * (B + 16)
def height (B : ℝ) := B * Real.exp 1
def kernel (a t : ℝ) := Real.exp (-(excess t / a))

theorem width_pos {B : ℝ} (hB : 1 ≤ B) : 0 < width B := by unfold width; linarith
theorem height_pos {B : ℝ} (hB : 1 ≤ B) : 0 < height B := by
  unfold height; exact mul_pos (by linarith) (Real.exp_pos _)

structure One (g : ℝ → ℝ) (p B : ℝ) : Prop where
  nn : ∀ t, 0 ≤ g t
  bounded : ∀ t, g t ≤ B
  norm : (∫ t, g t) = 1
  tail : (∫ t in outer, g t) = p
  logconc : ConcaveOn ℝ {t | 0 < g t} (fun t => Real.log (g t))
  right : 0 < p → 1 / 4 ≤ g (1 - B * p)
  left : 0 < p → 1 / 4 ≤ g (-(1 - B * p))

variable {g : ℝ → ℝ} {p B : ℝ}

theorem One.reflect (h : One g p B) : One (fun t => g (-t)) p B := by
  refine ⟨fun t => h.nn _, fun t => h.bounded _, (integral_neg_eq_self g volume).trans h.norm,
    ?_, ?_, h.left, fun hp => by simpa using h.right hp⟩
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

theorem One.low (h : One g p B) (hp : 0 < p) :
    ∃ y, 1 < y ∧ y < 1 + 16 * p ∧ g y ≤ 1 / 8 := by
  let s := Ioo 1 (1+16*p)
  have hi : Integrable g := Integrable.of_integral_ne_zero (h.norm.trans_ne one_ne_zero)
  have hs : s ⊆ outer := fun y hy => lt_of_lt_of_le hy.1 (le_abs_self _)
  have hle := setIntegral_mono_set hi.integrableOn (Eventually.of_forall h.nn)
    (Eventually.of_forall hs)
  rw [h.tail] at hle
  by_contra! ht
  have h1 : (∫ _ : ℝ in s, (1:ℝ)/8) ≤ ∫ t in s, g t := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => by norm_num)) hi.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet s from measurableSet_Ioo)] with y hy
    exact (ht y hy.1 hy.2).le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith : 1 ≤ 1+16*p)] at h1
  linarith

theorem One.decay (h : One g p B) (hp : 0 < p) (hB : 1 ≤ B) (x : ℝ) (hx : 0 ≤ x) :
    g x ≤ height B * kernel (width B * p) x := by
  have hw := width_pos hB
  have hw' := mul_pos hw hp
  have hb : 0 < B := by linarith
  obtain ⟨y, hy, hy', hgy⟩ := h.low hp
  let s := 1 - B * p
  have hs : s < 1 := sub_lt_self _ (mul_pos hb hp)
  have hsy : s < y := hs.trans hy
  have hgs : 1/4 ≤ g s := h.right hp
  have hgs' : 0 < g s := by linarith
  unfold height kernel
  rw [mul_assoc, ← Real.exp_add]
  rcases le_or_gt x y with hxy | hxy
  · have he : excess x ≤ width B * p := by
      unfold excess width
      rw [abs_of_nonneg hx]
      exact max_le (by nlinarith [mul_pos hb hp]) hw'.le
    have ha : 0 ≤ 1 + -(excess x / (width B * p)) := by
      linarith [(div_le_one hw').mpr he]
    exact (h.bounded x).trans (le_mul_of_one_le_right hb.le (Real.one_le_exp_iff.mpr ha))
  rcases (h.nn x).eq_or_lt with hz | hgx
  · rw [← hz]; positivity
  have hgy' : 0 < g y :=
    h.logconc.1.ordConnected.out (show s ∈ {t | 0 < g t} from hgs')
      (show x ∈ {t | 0 < g t} from hgx) (show y ∈ Icc s x from ⟨hsy.le, hxy.le⟩)
  have hlog : 1/2 ≤ Real.log (g s) - Real.log (g y) := by
    have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ g s / g y from
      (le_div_iff₀ hgy').mpr (by linarith))
    rw [Real.log_div hgs'.ne' hgy'.ne'] at h1
    linarith [Real.log_two_gt_d9]
  have hsl := h.logconc.neg.secant_mono_aux2
    (show s ∈ {t | 0 < g t} from hgs') (show x ∈ {t | 0 < g t} from hgx) hsy hxy
  simp only [Pi.neg_apply, neg_sub_neg] at hsl
  have hleft : 1 / (width B * p) ≤ (Real.log (g s) - Real.log (g y)) / (y-s) := by
    rw [div_le_div_iff₀ hw' (sub_pos.mpr hsy)]
    have hh := mul_le_mul_of_nonneg_right hlog hw'.le
    unfold s width at *
    linarith only [hh, hy']
  have hright := (le_div_iff₀ (sub_pos.mpr (hsy.trans hxy))).mp (hleft.trans hsl)
  have hle : excess x ≤ x - s := by
    unfold excess; rw [abs_of_nonneg hx]
    exact max_le (by linarith) (by linarith)
  apply (Real.log_le_log_iff hgx (by positivity)).mp
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hm := div_le_div_of_nonneg_right hle hw'.le
  rw [one_div, inv_mul_eq_div] at hright
  linarith only [hright, hm, Real.log_le_log hgs' (h.bounded s)]

theorem One.tail_bound (h : One g p B) (hp : 0 < p) (hB : 1 ≤ B) (x : ℝ) :
    g x ≤ height B * kernel (width B * p) x := by
  rcases le_total 0 x with hx | hx
  · exact h.decay hp hB x hx
  simpa [kernel, excess] using h.reflect.decay hp hB (-x) (neg_nonneg.mpr hx)

end Escape
end Diagonal
