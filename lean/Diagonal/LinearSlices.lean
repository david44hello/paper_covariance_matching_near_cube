-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearLaw
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Control of the normalized retained laws on closed levels. -/

def lost (p : Density n) (A : Set (V n)) := mass (Aᶜ.indicator p)
def omission (f p : Density n) (s : ℝ) :=
  lost (cube n) {x | s * p x ≤ f x}

variable {f F p : Density n} {A : Set (V n)} {t : ℝ} {v : V n}

lemma J_int (hf : IsLaw f) :
    Integrable (fun x => (Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2) := by
  have hc := cube_isLaw n
  refine (hf.integrable.add hc.integrable).mono'
    ((hf.upper.measurable.sqrt.sub hc.upper.measurable.sqrt).pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  rw [sub_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hc.nonneg x)]
  linarith [mul_nonneg (Real.sqrt_nonneg (f x)) (Real.sqrt_nonneg (cube n x))]

lemma J_omit (ha : MeasurableSet A) (hf : IsLaw (normalized (A.indicator p))) :
    lost (cube n) A ≤ J (normalized (A.indicator p)) := by
  apply integral_mono ((cube_isLaw n).integrable.indicator ha.compl) (J_int hf)
  intro x
  by_cases hx : x ∈ A
  · simpa [hx] using sq_nonneg (Real.sqrt (normalized (A.indicator p) x) - Real.sqrt (cube n x))
  · simp [hx, normalized, Real.sq_sqrt ((cube_isLaw n).nonneg x)]

lemma ind_rel (A : Set (V n)) (F : Density n) :
    relative (A.indicator F) = A.indicator (relative F) := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx, relative]

lemma ind_dev (ha : MeasurableSet A) (hF : Continuous F) :
    Integrable (relative (fun x => (A.indicator F x - 1) ^ 2)) ∧
    deviation (A.indicator F) ≤ deviation F + lost (cube n) A := by
  let g := relative (fun x => (F x - 1)^2)
  have hi : Integrable g := rel_int ((hF.sub (continuous_const (y := (1:ℝ)))).pow 2)
  have hj := (cube_isLaw n).integrable.indicator ha.compl
  have he : relative (fun x => (A.indicator F x - 1) ^ 2) =
      (fun x => A.indicator g x + Aᶜ.indicator (cube n) x) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx, relative, g]
  rw [he]
  refine ⟨(hi.indicator ha).add hj, ?_⟩
  change (∫ x, relative (fun x => (A.indicator F x - 1)^2) x) ≤ (∫ x, g x) + _
  rw [he, integral_add (hi.indicator ha) hj]
  exact add_le_add_left (integral_mono (hi.indicator ha) hi
    (indicator_le_self' (fun x _ => mul_nonneg (sq_nonneg _) ((cube_isLaw n).nonneg x)))) _

lemma mass_loss (ha : MeasurableSet A) (hF : Continuous F) :
    mass (relative F) - mass (A.indicator (relative F)) ≤
    2 * lost (cube n) A + deviation F := by
  have h := rel_int hF
  have h1 := ((cube_isLaw n).integrable.indicator ha.compl).const_mul (2:ℝ)
  have h2 : Integrable (fun x => (F x - 1)^2 * cube n x) :=
    rel_int ((hF.sub (continuous_const (y := (1:ℝ)))).pow 2)
  unfold mass lost deviation square moment
  rw [← integral_sub h (h.indicator ha)]
  have hh : Integrable (fun x => 2 * Aᶜ.indicator (cube n) x + (F x - 1)^2 * cube n x) :=
    h1.add h2
  refine (integral_mono (h.sub' (h.indicator ha)) hh ?_).trans ?_
  · intro x
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, mem_compl_iff, not_true_eq_false, not_false_eq_true,
        indicator_of_notMem, sub_self, mul_zero, zero_add]
      exact mul_nonneg (sq_nonneg _) ((cube_isLaw n).nonneg x)
    · simp only [hx, indicator_of_notMem, sub_zero, mem_compl_iff, not_false_eq_true,
        indicator_of_mem, relative]
      have h' : F x ≤ 2 + (F x - 1)^2 := by nlinarith [sq_nonneg (F x - 3/2)]
      linarith [mul_le_mul_of_nonneg_right h' ((cube_isLaw n).nonneg x)]
  · rw [integral_add h1 h2, integral_const_mul]
    exact le_rfl

def tolerance (K H : ℝ) :=
  min ((1/64:ℝ)^2 / 2) (((1/24) / slopeC K H / 2)^2 / 2)

lemma tol_pos {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) : 0 < tolerance K H := by
  have := slope_pos hK hH
  unfold tolerance
  positivity

lemma tilt_good {K H E : ℝ} (hF : deviation (factor t v) ≤ E)
    (hE : E ≤ tolerance K H) : Good (tilt t v) := by
  refine rel_good (rel_int (factor_cont t v))
    (rel_int (((factor_cont t v).sub (continuous_const (y := (1:ℝ)))).pow 2)) law_tilt ?_
  exact (hF.trans (hE.trans (min_le_left _ _))).trans (by norm_num)


lemma slices {K H E s : ℝ} (hK : 1 ≤ K) (hH : 0 < H) (hf : IsLaw f) (hs : 0 < s)
    (hd : deviation (factor t v) ≤ E) (hc : cost (tilt t v) ≤ E)
    (hE : E ≤ tolerance K H) (ha : omission f (tilt t v) s ≤ tolerance K H) :
    SmallSlice K H E (omission f (tilt t v) s) (tilt t v) (level f (tilt t v) s) := by
  let A := {x | s * tilt t v x ≤ f x}
  have hA : MeasurableSet A := level_meas hf.upper.measurable (tilt_meas t v) _
  have he : relative (A.indicator (factor t v)) = level f (tilt t v) s := ind_rel _ _
  have hi : Integrable (relative (A.indicator (factor t v))) := by
    rw [ind_rel]
    exact (rel_int (factor_cont t v)).indicator hA
  obtain ⟨hi', hd'⟩ := ind_dev hA (factor_cont t v)
  have hb : deviation (A.indicator (factor t v)) ≤ tolerance K H * 2 := by
    change lost (cube n) A ≤ _ at ha
    linarith
  have hr := rel_good hi hi' (by rw [he]; exact law_level hf hs)
    (by linarith [show tolerance K H ≤ (1/64)^2 / 2 from min_le_left _ _])
  have hm := rel_mean hr hi' (b := (1/24) / slopeC K H)
    (div_nonneg (by norm_num) (slope_pos hK hH).le)
    (by linarith [show tolerance K H ≤ ((1/24) / slopeC K H / 2)^2 / 2 from min_le_right _ _])
  rw [he] at hr hm
  refine ⟨tilt_good hd hE, hr, level_le (tilt_nonneg t v) s, hc,
    (mass_loss hA (factor_cont t v)).trans (by exact add_le_add_right hd _),
    J_omit hA hr.law, (le_div_iff₀' (slope_pos hK hH)).mp hm⟩

lemma omit_mono {s : ℝ} (hf : IsLaw f) (hn : 0 ≤ p) (hm : Measurable p) (hs : s ≤ 1) :
    omission f p s ≤ omission f p 1 := by
  apply integral_mono ((cube_isLaw n).integrable.indicator
    (level_meas hf.upper.measurable hm s).compl)
    ((cube_isLaw n).integrable.indicator (level_meas hf.upper.measurable hm 1).compl)
  intro x
  by_cases h : s * p x ≤ f x
  · simp [h, indicator]
    split <;> first | exact (cube_isLaw n).nonneg x | exact le_rfl
  · have h1 : ¬ 1 * p x ≤ f x :=
      fun hx => h ((mul_le_mul_of_nonneg_right hs (hn x)).trans hx)
    simp [h, indicator, show ¬ p x ≤ f x by simpa using h1]


end Linear
end Diagonal
