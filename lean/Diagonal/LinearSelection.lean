-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearWeighted
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Determination of the starting level by reflection and the choice
of the common fit from one path. -/

def start (f : Density n) := -Real.log (f 0 * 2^n)

lemma midpoint_min {f : Density n} (hf : IsLaw f) (x : V n) :
    min (f x) (f (-x)) ≤ f 0 := by
  rcases (hf.nonneg x).eq_or_lt with hx|hx
  · exact (min_le_left _ _).trans (hx.ge.trans (hf.nonneg _))
  rcases (hf.nonneg (-x)).eq_or_lt with hy|hy
  · exact (min_le_right _ _).trans (hy.ge.trans (hf.nonneg _))
  have hh : (1/2:ℝ) • x + (1/2:ℝ) • -x = 0 := by simp
  have h := hf.concave.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h0 : 0 < f ((1/2:ℝ) • x + (1/2:ℝ) • -x) :=
    hf.concave.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  rw [hh] at h0
  simp only [smul_eq_mul, hh] at h
  have hb := lt_min hx hy
  apply (Real.log_le_log_iff hb h0).mp
  linarith [Real.log_le_log hb (min_le_left _ _), Real.log_le_log hb (min_le_right _ _)]

lemma start_le {f : Density n} (hf : IsLaw f)
    (he : L1 (fun x => f x - cube n x) ≤ 1/4) :
    0 < f 0 ∧ start f ≤ 4 * L1 (fun x => f x - cube n x) := by
  let g := fun x => |f x - cube n x|
  have hi : Integrable g := (hf.integrable.sub (cube_isLaw n).integrable).abs
  have hn : Integrable (fun x => g (-x)) := hi.comp_neg
  let a := f 0 * 2^n
  have h : 1-a ≤ 2 * L1 (fun x => f x - cube n x) := by
    have h' := integral_mono ((cube_isLaw n).integrable.const_mul (1-a))
      (show Integrable (fun x => g x + g (-x)) from hi.add hn) (by
        intro x
        change (1-a) * cube n x ≤ g x + g (-x)
        by_cases hx : x ∈ Q n
        · have hy : -x ∈ Q n := by intro i; simpa using hx i
          have h0 : a * cube n x = f 0 := by
            unfold a
            rw [cube_eq_on hx]
            field_simp
          have hy' : cube n (-x) = cube n x := by rw [cube_eq_on hy, cube_eq_on hx]
          unfold g
          rw [hy']
          rcases min_le_iff.mp (midpoint_min hf x) with h|h
          · linarith [neg_le_abs (f x - cube n x), abs_nonneg (f (-x) - cube n x)]
          · linarith [neg_le_abs (f (-x) - cube n x), abs_nonneg (f x - cube n x)]
        · rw [cube_off n x hx, mul_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [integral_const_mul, (cube_isLaw n).mass, integral_add hi hn, integral_neg_eq_self] at h'
    change _ ≤ 2 * ∫ x, g x
    linarith
  have ha : 1/2 ≤ a := by linarith
  have ha' : 0 < a := by linarith
  have hf0 : 0 < f 0 := pos_of_mul_pos_left ha' (by positivity)
  refine ⟨hf0, ?_⟩
  have hh := Real.one_sub_inv_le_log_of_pos ha'
  have hi' : 0 ≤ L1 (fun x => f x - cube n x) := integral_nonneg fun _ => abs_nonneg _
  change -Real.log a ≤ _
  have hg : a⁻¹ ≤ 1 + 4 * L1 (fun x => f x - cube n x) := by
    rw [inv_le_iff_one_le_mul₀ ha']
    nlinarith
  linarith

/-- Open variational input. Path contains the continuous mass and active
probability, the limiting mass at the supporting slope, and stationarity.
No size estimate or active constraint is assumed here. -/
def Variational : Prop := ∀ {n : ℕ} [NeZero n] {f : Density n},
  IsLaw f → OnCube f → 0 < f 0 → L1 (fun x => f x - cube n x) ≤ 1/4 →
    ∃ Vt : ℝ → V n, Path f (start f) Vt


theorem selection {ρ R K τ : ℝ} (hi : Hellinger ρ R) (hR : 0 < R)
    (hs : ProjectionBound K τ) (hK : 0 < K) (hτ : 0 < τ) (hm : Variational) :
    Selection ρ := by
  intro δ hδ hδ1
  have hd : δ ≤ 1 := by linarith
  let C := R/2 + 1 + 1
  let V₀ := 24000000000000 * (R/2 + K + 1)
  let W := Real.sqrt productC * V₀
  let T := 10 * (C + W + 1) / δ
  let D := T + V₀ + 4000000000 * C
  have hC : 0 < C := by unfold C; positivity
  have hV : 0 < V₀ := by unfold V₀; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  have ht1 : 10 * (C + W + 1) = T * δ := (div_mul_cancel₀ _ hδ.ne').symm
  have ht2 : 10 * (C + W + 1) ≤ T :=
    ht1.le.trans (mul_le_of_le_one_right hT.le hd)
  let ε := min (τ/R) ((1/(2*D))^2)
  refine ⟨D^2, ε, by positivity, by unfold ε; positivity, ?_⟩
  intro n hn f hf hc hp hz he
  let r := Real.sqrt (Z f)
  have hr : 0 < r := Real.sqrt_pos.mpr hz
  have hr2 : r^2 = Z f := Real.sq_sqrt hz.le
  have hrD : D*r ≤ 1/2 := by
    have h := (Real.sqrt_le_iff.mpr ⟨by positivity, he.trans (min_le_right _ _)⟩ :
      Real.sqrt (Z f) ≤ 1/(2*D))
    rw [le_div_iff₀ (by positivity : 0 < 2*D)] at h
    unfold r
    linarith
  have hJ := (hi hf hc hp).trans ((le_div_iff₀' hR).mp (he.trans (min_le_left _ _)))
  have hL : L1 (fun x => f x - cube n x) ≤ C*r := by
    have h1 : moment (fun _ : V n => (1:ℝ)^2) f ≤ 1 := by
      simp [moment, hf.mass]
    have h := weighted_hell hi hf hc hp hz (g := fun _ => 1) continuous_const h1 (square_one n).le
    simpa only [one_mul, r, C, L1] using h
  have hV' : V₀*r < 1 := by
    have h : V₀ ≤ D := by unfold D; linarith
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  have hT' : T*r ≤ 1 := by
    have h : T ≤ D := by unfold D; linarith
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  have ht3 := mul_le_mul_of_nonneg_right ht2 hr.le
  have hL' : L1 (fun x => f x - cube n x) ≤ 1/4 := by
    linarith [mul_nonneg hW hr.le]
  obtain ⟨h0,ha⟩ := start_le hf hL'
  obtain ⟨Vt,hp'⟩ := hm hf hc h0 hL'
  have ha' : start f < T*r := by linarith [mul_nonneg hW hr.le, mul_pos hC hr]
  have slope (t : ℝ) (hat : start f < t) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      len (Vt t) ≤ V₀*r := by
    have h : min (len (Vt t)) 1 ≤ V₀*r :=
      centered_slope hi hR hK hs hf hc hp hz hJ ht ht' (hp'.centered t hat)
    exact (min_le_iff.mp h).resolve_right hV'.not_ge
  have ht0 := mul_pos hT hr
  have hv := slope _ ha' ht0.le hT'
  have hw : Real.sqrt productC * len (Vt (T*r)) ≤ W*r := by
    unfold W
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
  obtain ⟨hi', hi''⟩ := high_point hf ht0.le hT' (hv.trans hV'.le)
  have hmass : Z f ≤ mass (excess f (tilt (T*r) (Vt (T*r)))) := by
    have hr1 : r ≤ 1 := by linarith [mul_nonneg hW hr.le, mul_pos hC hr]
    apply le_trans _ hi''
    linarith [mul_le_mul_of_nonneg_left hr1 hr.le, mul_nonneg hW hr.le, mul_pos hC hr]
  have hfew : inactive f (tilt (T*r) (Vt (T*r))) ≤ δ := by
    apply le_of_mul_le_mul_left _ ht0
    linarith [congrArg (fun x => x*r) ht1, mul_nonneg hW hr.le, mul_pos hC hr]
  obtain ⟨s,⟨hsa,hst⟩,ch⟩ := hp'.choose hz ha' hmass hfew
  refine ⟨s, Vt s, ch, ?_⟩
  have hfinal : |s| + len (Vt s) ≤ D*r := by
    unfold D
    rcases le_total s 0 with h|h
    · have hb := active_axis hf h hδ1.le ch.few
      linarith [mul_pos hV hr]
    · rw [abs_of_nonneg h]
      linarith [slope s hsa h (hst.trans hT'), mul_pos hC hr]
  have hh := pow_le_pow_left₀ (by have := len_nonneg (Vt s); positivity) hfinal 2
  rw [add_sq, sq_abs, mul_pow, hr2, len_sq] at hh
  linarith [mul_nonneg (abs_nonneg s) (len_nonneg (Vt s))]


end Linear
end Diagonal
