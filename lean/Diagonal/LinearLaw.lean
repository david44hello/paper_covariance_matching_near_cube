-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearPerturb
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Log-concavity and representatives for the one-sided construction. -/

def factor (t : ℝ) (v : V n) : Density n := fun x => Real.exp (-t + dot v x)
def tilt (t : ℝ) (v : V n) : Density n := relative (factor t v)
def kernel (t : ℝ) (v : V n) : Density n := fun x => factor t v x * ((2:ℝ)^n)⁻¹
def active (f : Density n) (t : ℝ) (v : V n) (s : ℝ) :=
  Q n ∩ {x | s * kernel t v x ≤ f x}

lemma factor_cont (t : ℝ) (v : V n) : Continuous (factor t v) :=
  (continuous_const.add (dot_cont v)).rexp

lemma kernel_cont (t : ℝ) (v : V n) : Continuous (kernel t v) :=
  (factor_cont t v).mul continuous_const

lemma kernel_pos (t : ℝ) (v x : V n) : 0 < kernel t v x := by
  unfold kernel factor
  positivity

lemma tilt_nonneg (t : ℝ) (v : V n) : 0 ≤ tilt t v :=
  fun x => mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x)

lemma tilt_meas (t : ℝ) (v : V n) : Measurable (tilt t v) :=
  (factor_cont t v).measurable.mul (cube_isLaw n).upper.measurable

lemma tilt_box (t : ℝ) (v : V n) {x : V n} (hx : x ∈ Q n) :
    tilt t v x = kernel t v x := by simp [tilt, relative, kernel, cube_eq_on hx]

lemma tilt_eq (t : ℝ) (v : V n) : tilt t v = (Q n).indicator (kernel t v) := by
  ext x
  by_cases hx : x ∈ Q n
  · simp [hx, tilt_box t v hx]
  · simp [hx, tilt, relative, cube_off n x hx]

lemma kernel_affine (t : ℝ) (v x y : V n) {a b : ℝ} (hab : a + b = 1) :
    Real.log (kernel t v (a • x + b • y)) =
      a * Real.log (kernel t v x) + b * Real.log (kernel t v y) := by
  have h (z : V n) : Real.log (kernel t v z) = -t + dot v z + Real.log (((2:ℝ)^n)⁻¹) := by
    rw [kernel, factor, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hd : dot v (a • x + b • y) = a * dot v x + b * dot v y := by
    simp [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  rw [h, h, h, hd, show b = 1 - a by linarith]
  ring

variable {p f : Density n} {v : V n} {s t : ℝ}

lemma law_normalize (hn : 0 ≤ p) (hu : UpperSemicontinuous p)
    (hl : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x))) (hm : 0 < mass p) :
    IsLaw (normalized p) := by
  refine ⟨fun x => div_nonneg (hn x) hm.le, ?_, ?_, ?_⟩
  · unfold normalized
    rw [integral_div, show (∫ x, p x) = mass p by rfl, div_self hm.ne']
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro y
    have h : normalized p ⁻¹' Ici y = p ⁻¹' Ici (y * mass p) := by
      ext x
      exact le_div_iff₀ hm
    rw [h]
    exact hu.isClosed_preimage _
  · have he : {x | 0 < normalized p x} = {x | 0 < p x} := by
      ext x
      simpa [normalized] using (lt_div_iff₀ (a := (0:ℝ)) (b := p x) hm)
    rw [he]
    refine ⟨hl.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := hl.1 hx hy ha hb hab
    have h := hl.2 hx hy ha hb hab
    change 0 < p x at hx
    change 0 < p y at hy
    change 0 < p (a • x + b • y) at hz
    simp only [smul_eq_mul] at h
    simp only [normalized, Real.log_div hx.ne' hm.ne', Real.log_div hy.ne' hm.ne',
      Real.log_div hz.ne' hm.ne', smul_eq_mul]
    linarith [congrArg (fun c => c * Real.log (mass p)) hab]

lemma law_kernel {A : Set (V n)} (ha : IsClosed A) (hc : Convex ℝ A)
    (hm : 0 < mass (A.indicator (kernel t v))) :
    IsLaw (normalized (A.indicator (kernel t v))) := by
  apply law_normalize (indicator_nonneg (fun x _ => (kernel_pos t v x).le)) _ _ hm
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro y
    by_cases hy : y ≤ 0
    · have h : (A.indicator (kernel t v)) ⁻¹' Ici y = univ := by
        ext x
        simp [indicator]
        split <;> first | exact hy | exact hy.trans (kernel_pos _ _ _).le
      rw [h]
      exact isClosed_univ
    · have h : (A.indicator (kernel t v)) ⁻¹' Ici y = A ∩ (kernel t v ⁻¹' Ici y) := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, hy]
      rw [h]
      exact ha.inter (isClosed_Ici.preimage (kernel_cont t v))
  · have he : {x | 0 < A.indicator (kernel t v) x} = A := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, kernel_pos t v x]
    rw [he]
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [indicator_of_mem hx, indicator_of_mem hy,
      indicator_of_mem (hc hx hy ha hb hab), smul_eq_mul, kernel_affine t v x y hab, le_refl]

lemma law_tilt (hm : 0 < mass (tilt t v)) : IsLaw (normalized (tilt t v)) := by
  rw [tilt_eq] at hm ⊢
  exact law_kernel (Q_body n).1.isClosed (Q_body n).2.1 hm

lemma level_eq (f : Density n) (t : ℝ) (v : V n) (s : ℝ) :
    level f (tilt t v) s = (active f t v s).indicator (kernel t v) := by
  ext x
  by_cases hx : x ∈ Q n
  · simp [level, active, indicator, hx, tilt_box t v hx]
  · simp [level, active, indicator, hx, tilt, relative, cube_off n x hx]

lemma law_level (hf : IsLaw f) (hs : 0 < s)
    (hm : 0 < mass (level f (tilt t v) s)) :
    IsLaw (normalized (level f (tilt t v) s)) := by
  rw [level_eq] at hm ⊢
  refine law_kernel ((Q_body n).1.isClosed.inter ?_) ?_ hm
  · have hn : Continuous (fun x => -(s * kernel t v x)) :=
      (continuous_const.mul (kernel_cont t v)).neg
    have hu := hf.upper.add hn.upperSemicontinuous
    have he : {x | s * kernel t v x ≤ f x} =
        (fun x => f x + -(s * kernel t v x)) ⁻¹' Ici 0 := by
      ext x; simp [← sub_eq_add_neg]
    rw [he]
    exact hu.isClosed_preimage 0
  · intro x hx y hy a b ha hb hab
    refine ⟨(Q_body n).2.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hx' := (mul_pos hs (kernel_pos t v x)).trans_le hx.2
    have hy' := (mul_pos hs (kernel_pos t v y)).trans_le hy.2
    have he (z : V n) := Real.log_mul hs.ne' (kernel_pos t v z).ne'
    have hz : 0 < f (a • x + b • y) := hf.concave.1 hx' hy' ha hb hab
    apply (Real.log_le_log_iff (mul_pos hs (kernel_pos _ _ _)) hz).mp
    have h := hf.concave.2 hx' hy' ha hb hab
    simp only [smul_eq_mul] at h
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hs (kernel_pos _ _ _)) hx.2) ha
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hs (kernel_pos _ _ _)) hy.2) hb
    rw [he, kernel_affine t v x y hab]
    rw [he] at h1 h2
    linarith [congrArg (fun c => c * Real.log s) hab]

end Linear
end Diagonal
