-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearCube
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Integration of the retained levels. Closed levels allow the upper
semicontinuous representative in IsLaw. Their integrals equal the ones
with strict inequalities because the level variable is atomless. -/

def mass (p : Density n) := ∫ x, p x
def traceScore (p : Density n) := ∫ x, score x * p x
def level (f p : Density n) (s : ℝ) : Density n :=
  {x | s * p x ≤ f x}.indicator p
def excess (f p : Density n) : Density n := fun x => max (f x - p x) 0
def levels := (volume : Measure ℝ).restrict (Ioc 0 1)

instance levels_finite : IsFiniteMeasure levels := by unfold levels; infer_instance

lemma levels_const (a : ℝ) : (∫ _s, a ∂levels) = a := by
  simp [levels, Real.volume_real_Ioc]

lemma level_meas {p f : Density n} (hf : Measurable f) (hp : Measurable p) (s : ℝ) :
    MeasurableSet {x | s * p x ≤ f x} :=
  measurableSet_le (hp.const_mul _) hf

lemma level_off {p f : Density n} (hc : OnCube p) (s : ℝ) : OnCube (level f p s) := by
  intro x hx
  simp [level, indicator, hc x hx]

lemma level_nonneg {p f : Density n} (hp : 0 ≤ p) (s : ℝ) : 0 ≤ level f p s :=
  indicator_nonneg (fun x _ => hp x)

lemma level_le {p f : Density n} (hp : 0 ≤ p) (s : ℝ) : level f p s ≤ p :=
  fun x => by simp [level, indicator]; split <;> first | exact le_rfl | exact hp x

lemma integral_level {p f : Density n} (hp : 0 ≤ p) (hf : 0 ≤ f) (x : V n) :
    (∫ s, level f p s x ∂levels) = f x - excess f p x := by
  have hx : 0 ≤ p x := hp x
  have hy : 0 ≤ f x := hf x
  rcases hx.eq_or_lt with hx | hx
  · simp [level, indicator, ← hx, excess, max_eq_left hy]
  let b := min 1 (f x / p x)
  have hb : 0 ≤ b := le_min zero_le_one (div_nonneg hy hx.le)
  have he : ∀ s ∈ Ioc (0:ℝ) 1, level f p s x = (Ioc 0 b).indicator (fun _ => p x) s := by
    intro s hs
    simp [level, indicator, b, hs.1, hs.2, le_min_iff, le_div_iff₀ hx]
  unfold levels
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
      (Ioc_subset_Ioc_right (min_le_left _ _)), setIntegral_const, Real.volume_real_Ioc,
    sub_zero, max_eq_left hb, smul_eq_mul, excess]
  by_cases hh : f x ≤ p x
  · rw [show b = f x / p x from min_eq_right ((div_le_one hx).mpr hh),
      div_mul_cancel₀ _ hx.ne', max_eq_right (sub_nonpos.mpr hh), sub_zero]
  · rw [show b = 1 from min_eq_left ((one_le_div hx).mpr (le_of_not_ge hh)),
      one_mul, max_eq_left (sub_nonneg.mpr (le_of_not_ge hh))]
    ring

/-- Signed layer cake for any test integrable against the tilt. -/
lemma layers_test {f p : Density n} (hf : IsLaw f) (hp : 0 ≤ p) (hm : Measurable p)
    (g : Density n) (hi : Integrable (fun x => g x * p x)) :
    Integrable (fun s => ∫ x, g x * level f p s x) levels ∧
    (∫ s, ∫ x, g x * level f p s x ∂volume ∂levels) =
      ∫ x, g x * (f x - excess f p x) := by
  have hs : MeasurableSet {z : ℝ × V n | z.1 * p z.2 ≤ f z.2} :=
    measurableSet_le (measurable_fst.mul (hm.comp measurable_snd))
      (hf.upper.measurable.comp measurable_snd)
  have hi' : Integrable (Function.uncurry fun s x => g x * level f p s x)
      (levels.prod volume) := by
    convert (hi.comp_snd levels).indicator hs using 1
    ext ⟨s, x⟩
    simp [Function.uncurry, level, indicator, mul_ite]
  refine ⟨hi'.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi']
  simp_rw [integral_const_mul, integral_level hp hf.nonneg]


lemma excess_int {f p : Density n} (hf : Integrable f) (hp : Integrable p) :
    Integrable (excess f p) := (hf.sub hp).pos_part

lemma excess_off {f p : Density n} (hf : OnCube f) (hp : OnCube p) :
    OnCube (excess f p) := by
  intro x hx
  simp [excess, hf x hx, hp x hx]

lemma layers_mass {f p : Density n} (hf : IsLaw f) (hp : 0 ≤ p) (hm : Measurable p)
    (hi : Integrable p) :
    Integrable (fun s => mass p - mass (level f p s)) levels ∧
    (∫ s, mass p - mass (level f p s) ∂levels) = mass p - 1 + mass (excess f p) := by
  have h := layers_test hf hp hm (fun _ => 1) (by simpa using hi)
  simp only [one_mul, integral_sub hf.integrable (excess_int hf.integrable hi), hf.mass] at h
  refine ⟨(integrable_const _).sub h.1, ?_⟩
  unfold mass
  rw [integral_sub (integrable_const _) h.1, levels_const, h.2]
  ring

lemma layers_proj {f p : Density n} (hf : IsLaw f) (hc : OnCube f)
    (hp : 0 ≤ p) (hm : Measurable p) (hi : Integrable p) (ho : OnCube p)
    (hz : Centered (excess f p)) (u : V n) :
    Integrable (fun s => proj u p - proj u (level f p s)) levels ∧
    (∫ s, proj u p - proj u (level f p s) ∂levels) = proj u p - proj u f := by
  have h := layers_test hf hp hm (dot u) (dot_int hi ho u)
  have hl (s : ℝ) := proj_eq (hi.indicator (level_meas hf.upper.measurable hm s))
    (level_off (f := f) ho s) u
  change ∀ s, proj u (level f p s) = ∫ x, dot u x * level f p s x at hl
  simp_rw [← hl] at h
  refine ⟨(integrable_const _).sub h.1, ?_⟩
  rw [integral_sub (integrable_const _) h.1, levels_const, h.2]
  simp_rw [mul_sub]
  rw [integral_sub (dot_int hf.integrable hc u)
    (dot_int (excess_int hf.integrable hi) (excess_off hc ho) u),
    ← proj_eq hf.integrable hc, ← proj_eq (excess_int hf.integrable hi) (excess_off hc ho)]
  unfold Centered at hz
  simp [proj, hz, dot]

lemma layers_score {f p : Density n} (hf : IsLaw f) (hc : OnCube f)
    (hp : 0 ≤ p) (hm : Measurable p) (hi : Integrable p) (ho : OnCube p)
    (hw : 0 ≤ traceScore (excess f p)) :
    Integrable (fun s => traceScore (level f p s)) levels ∧
    (∫ s, traceScore (level f p s) ∂levels) ≤ Z f := by
  obtain ⟨h, h'⟩ := layers_test hf hp hm score (score_int hi ho)
  refine ⟨h, ?_⟩
  unfold traceScore at *
  rw [h']
  simp_rw [mul_sub]
  rw [integral_sub (score_int hf.integrable hc)
    (score_int (excess_int hf.integrable hi) (excess_off hc ho)), score_law hf hc]
  nlinarith [sq_nonneg (meanNorm f)]

end Linear
end Diagonal
