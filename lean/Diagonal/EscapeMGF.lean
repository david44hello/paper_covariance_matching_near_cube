-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeRough
public import Diagonal.EscapeTilt
public import Diagonal.EscapeCov
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! A small exponential moment from the one-dimensional second moment.
Only the one-sided bound is needed because both signs of v are allowed. -/
variable {p B : ℝ} {g : ℝ → ℝ}

theorem core_point (h : RealLaw g p) (hi : Integrable (fun t => t ^ 2 * g t))
    (hvar : (∫ t, t ^ 2 * g t) ≤ 1) :
    ∃ s ∈ Icc (-2 : ℝ) 2, 1/8 ≤ g s := by
  let I : Set ℝ := Icc (-2) 2
  have hI : MeasurableSet I := measurableSet_Icc
  have hpt (t : ℝ) : g t ≤ I.indicator g t + 1/4 * (t^2 * g t) := by
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (h.nn t)))
    rw [indicator_of_notMem ht, zero_add]
    have hh : 2 < |t| := lt_of_not_ge (mt abs_le.mp ht)
    linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ t^2 by nlinarith [sq_abs t]) (h.nn t)]
  have hh := integral_mono h.int ((h.int.indicator hI).add (hi.const_mul _)) hpt
  simp only [Pi.add_apply] at hh
  rw [h.norm, integral_add (h.int.indicator hI) (hi.const_mul _), integral_indicator hI,
    integral_const_mul] at hh
  by_contra! hn
  have ht : (∫ t in I, g t) ≤ ∫ _t in I, (1:ℝ)/8 := by
    apply integral_mono_ae h.int.integrableOn (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    filter_upwards [ae_restrict_mem hI] with x hx
    exact (hn x hx).le
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-2:ℝ) ≤ 2), smul_eq_mul] at ht
  linarith

theorem far_point (h : RealLaw g p) :
    ∃ y ∈ Ioo (8:ℝ) 40, g y ≤ 1/16 := by
  by_contra! hn
  have ht : (∫ _ : ℝ in Ioo 8 40, (1:ℝ)/16) ≤ ∫ t in Ioo (8:ℝ) 40, g t := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => by norm_num) h.int.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hn t ht).le
  have hh := ht.trans (setIntegral_le_integral h.int (Eventually.of_forall h.nn))
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num : (8:ℝ) ≤ 40), smul_eq_mul,
    h.norm] at hh
  norm_num at hh

theorem far_bound (h : RealLaw g p) (hi : Integrable (fun t => t ^ 2 * g t))
    (hvar : (∫ t, t ^ 2 * g t) ≤ 1) {x : ℝ} (hx : 40 < x) :
    g x ≤ Real.exp (1 - x / 100) := by
  rcases (h.nn x).eq_or_lt with hz | hg
  · rw [← hz]; positivity
  obtain ⟨s, hs, hgs⟩ := core_point h hi hvar
  obtain ⟨y, hy, hgy⟩ := far_point h
  have hgs' : 0 < g s := by linarith
  have hsy : s < y := by linarith [hs.2, hy.1]
  have hyx : y < x := hy.2.trans hx
  have hgy' : 0 < g y := h.logconc.1.ordConnected.out
    (show s ∈ {t | 0 < g t} from hgs') (show x ∈ {t | 0 < g t} from hg)
    (show y ∈ Icc s x from ⟨hsy.le, hyx.le⟩)
  have hlog := Real.log_le_log (show 0 < 2*g y by positivity) (show 2*g y ≤ g s by linarith)
  rw [Real.log_mul (by norm_num) hgy'.ne'] at hlog
  have hslope := h.logconc.slope_anti_adjacent (show s ∈ {t | 0 < g t} from hgs')
    (show x ∈ {t | 0 < g t} from hg) hsy hyx
  have hb : (Real.log (g y) - Real.log (g s)) / (y-s) ≤ -(1/100) :=
    (div_le_iff₀ (sub_pos.mpr hsy)).mpr (by
      linarith only [hlog, Real.log_two_gt_d9, hs.1, hy.2])
  have h1 := (div_le_iff₀ (sub_pos.mpr hyx)).mp (hslope.trans hb)
  exact (Real.log_le_iff_le_exp hg).mp (by
    linarith only [h1, hy.2, Real.log_nonpos hgy'.le (by linarith : g y ≤ 1)])

theorem real_mgf (h : RealLaw g p) (hm : Measurable g)
    (hi : Integrable (fun t => t ^ 2 * g t)) (hvar : (∫ t, t ^ 2 * g t) ≤ 1)
    (hB : 1000 ≤ B) :
    0 < (∫ t, Real.exp (t/B) * g t) ∧ (∫ t, Real.exp (t/B) * g t) ≤ B := by
  let w := (Ioi (0:ℝ)).indicator (fun t => Real.exp ((-1/200) * t))
  have hw : (∫ t, w t) = 200 := by
    unfold w
    rw [integral_indicator measurableSet_Ioi,
      integral_exp_mul_Ioi (by norm_num : (-1:ℝ)/200 < 0)]
    norm_num
  have hw' : Integrable w := Integrable.of_integral_ne_zero (by rw [hw]; norm_num)
  have hb : 0 < B := by linarith
  have hn (t : ℝ) : 0 ≤ Real.exp (t/B) * g t := mul_nonneg (Real.exp_nonneg _) (h.nn t)
  have hpt (t : ℝ) : Real.exp (t/B)*g t ≤ 3*g t + 3*w t := by
    rcases le_or_gt t 40 with ht | ht
    · have h1 : Real.exp (t/B) ≤ 3 := (Real.exp_le_exp.mpr
        ((div_le_one hb).mpr (by linarith : t ≤ B))).trans (Real.exp_one_lt_three.le)
      exact (mul_le_mul_of_nonneg_right h1 (h.nn t)).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => Real.exp_nonneg _) t)))
    refine (mul_le_mul_of_nonneg_left (far_bound h hi hvar ht) (Real.exp_nonneg _)).trans
      (le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (h.nn t)) ?_)
    unfold w
    rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from (by linarith : 0 < t)), ← Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_nonneg _))
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : t / B ≤ t / 200 := div_le_div_of_nonneg_left (by linarith) (by norm_num)
      (by linarith)
    linarith only [hh]
  have hi' : Integrable (fun t => Real.exp (t/B)*g t) := by
    apply ((h.int.const_mul 3).add (hw'.const_mul 3)).mono'
      (show Measurable (fun t => Real.exp (t/B)*g t) by fun_prop).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t)]
    exact hpt t
  constructor
  · apply lt_of_le_of_ne (integral_nonneg hn)
    intro hz
    have ha := (integral_eq_zero_iff_of_nonneg hn hi').mp hz.symm
    have he : g =ᵐ[volume] 0 := by
      filter_upwards [ha] with t ht
      exact (mul_eq_zero.mp ht).resolve_left (Real.exp_pos _).ne'
    exact one_ne_zero (h.norm.symm.trans (integral_eq_zero_of_ae he))
  have h1 := integral_mono hi' ((h.int.const_mul 3).add (hw'.const_mul 3)) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add (h.int.const_mul _) (hw'.const_mul _), integral_const_mul,
    integral_const_mul, h.norm, hw] at h1
  linarith


/-- Prékopa for a linear projection. The supplied moment is only a
finiteness assertion, with no bound on the value of the moment. -/
def Lines (f : Density n) : Prop :=
  ∀ v : V n, 0 < len2 v → ∃ q : ℝ → ℝ, Measurable q ∧ (∀ t, 0 ≤ q t) ∧
    ConcaveOn ℝ {t | 0 < q t} (fun t => Real.log (q t)) ∧
    Integrable (fun t => t ^ 2 * q t) ∧
    ∀ φ : ℝ → ℝ, Measurable φ →
      (∫ x, φ (proj v x / Real.sqrt (len2 v)) * f x) = ∫ t, φ t * q t

theorem mgf_bound (hf : IsLaw f) (hop : Op f 1) (hl : Lines f) (hB : 1000 ≤ B)
    (v : V n) (hv : 0 < len2 v) :
    0 < (∫ x, Real.exp (slope B v x) * f x) ∧ (∫ x, Real.exp (slope B v x) * f x) ≤ B := by
  obtain ⟨q, hm, hn, hlog, hi, hq⟩ := hl v hv
  have hnorm := hq (fun _ => 1) measurable_const
  simp only [one_mul, hf.mass] at hnorm
  have hg : RealLaw q (∫ t in outer, q t) := ⟨hn, hnorm.symm, rfl, hlog⟩
  have hvar : (∫ t, t ^ 2 * q t) ≤ 1 := by
    rw [← hq (fun t => t^2) (by fun_prop)]
    simp_rw [div_pow, Real.sq_sqrt hv.le, div_mul_eq_mul_div]
    rw [integral_div, div_le_iff₀ hv]
    exact hop v
  have h := real_mgf hg hm hi hvar hB
  rw [← hq (fun t => Real.exp (t/B)) (by fun_prop)] at h
  have he (x : V n) : slope B v x = proj v x / Real.sqrt (len2 v) / B := by
    unfold slope; ring
  simp_rw [he]
  exact h

/-- Fubini for a coordinate and Prékopa for its tilted sections. -/
def RawSections (f : Density n) (i : Fin n) (g : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ μ : ℝ → Measure (V n),
    (∀ φ : Density n, Measurable φ → Integrable (fun x => φ x * f x) → ∀ s : Set ℝ, MeasurableSet s →
      (∫ x in {x | x i ∈ s}, φ x * f x) = ∫ t in s, ∫ x, φ x ∂μ t) ∧
    (∀ s, Integrable (fun _ => (1:ℝ)) (μ s)) ∧ (∀ s, (∫ _x, (1:ℝ) ∂μ s) = g s) ∧
    ∀ v : V n, 0 < len2 v →
      (∀ t, Integrable (fun x => Real.exp (slope B v x)) (μ t)) ∧
      ∀ t s, tilted μ (slope B v) t * tilted μ (slope B v) s ≤
        tilted μ (slope B v) ((t+s)/2) ^ 2

theorem sections_of_raw (hf : IsLaw f) (hop : Op f 1) (hl : Lines f) (hB : 1000 ≤ B)
    {i : Fin n} (hs : RawSections f i g B) : Sections f i g B := by
  obtain ⟨μ, hμ, hi, hg, ht⟩ := hs
  refine ⟨μ, fun φ hφ hInt => hμ φ hφ hInt outer measurable_outer, hi, hg, ?_⟩
  intro v hv
  have h := mgf_bound hf hop hl hB v hv
  have he := hμ (fun x => Real.exp (slope B v x)) (by unfold slope proj; fun_prop)
    (Integrable.of_integral_ne_zero h.1.ne') univ
    MeasurableSet.univ
  simp only [mem_univ, ofPred_true, setIntegral_univ] at he
  rw [he] at h
  exact ⟨(ht v hv).1, Integrable.of_integral_ne_zero h.1.ne', h.2, (ht v hv).2⟩

end Escape
end Diagonal
