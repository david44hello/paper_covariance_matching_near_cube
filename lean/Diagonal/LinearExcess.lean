-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearSlope
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Log-concavity of the positive error and its score. -/

/-- Divide both summands by the geometric mean of the two totals,
then use convexity of exp separately on each summand. -/
private lemma exp_interp {a b c d e g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hg : 0 < g) :
    Real.exp (a * Real.log c + b * Real.log d) /
      Real.exp (a * Real.log e + b * Real.log g) ≤ a * (c / e) + b * (d / g) := by
  rw [← Real.exp_sub, show a * Real.log c + b * Real.log d -
      (a * Real.log e + b * Real.log g) =
      a * (Real.log c - Real.log e) + b * (Real.log d - Real.log g) by ring]
  have h := convexOn_exp.2 (mem_univ (Real.log c - Real.log e))
    (mem_univ (Real.log d - Real.log g)) ha hb hab
  simpa only [smul_eq_mul, Real.exp_sub, Real.exp_log hc, Real.exp_log hd,
    Real.exp_log he, Real.exp_log hg] using h

variable {f : Density n} {t : ℝ} {v : V n}

lemma excess_kernel (ho : OnCube f) (t : ℝ) (v x : V n) :
    excess f (tilt t v) x = max (f x - kernel t v x) 0 := by
  by_cases hx : x ∈ Q n
  · simp [excess, tilt_box t v hx]
  · simp [excess, ho x hx, tilt, relative, cube_off n x hx, (kernel_pos t v x).le]

lemma excess_concave (hf : IsLaw f) (ho : OnCube f) (t : ℝ) (v : V n) :
    ConcaveOn ℝ {x | 0 < excess f (tilt t v) x}
      (fun x => Real.log (excess f (tilt t v) x)) := by
  let w := excess f (tilt t v)
  have hw (x : V n) : w x = max (f x - kernel t v x) 0 := excess_kernel ho t v x
  have aux {x : V n} (hx : 0 < w x) : 0 < f x ∧ w x + kernel t v x = f x := by
    rw [hw] at hx ⊢
    have h : 0 < f x - kernel t v x := (lt_max_iff.mp hx).resolve_right (lt_irrefl _)
    rw [max_eq_left h.le, sub_add_cancel]
    exact ⟨by linarith [kernel_pos t v x], rfl⟩
  have bound {x y : V n} (hx : 0 < w x) (hy : 0 < w y)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Real.exp (a * Real.log (w x) + b * Real.log (w y)) ≤ w (a • x + b • y) := by
    obtain ⟨h₁, h₁'⟩ := aux hx
    obtain ⟨h₂, h₂'⟩ := aux hy
    have h₃ : 0 < f (a • x + b • y) := hf.concave.1 h₁ h₂ ha hb hab
    have h₄ := Real.exp_le_exp.mpr (hf.concave.2 h₁ h₂ ha hb hab)
    simp only [smul_eq_mul, Real.exp_log h₃] at h₄
    have hl := add_le_add (exp_interp ha hb hab hx hy h₁ h₂)
      (exp_interp ha hb hab (kernel_pos t v x) (kernel_pos t v y) h₁ h₂)
    rw [← add_div, ← kernel_affine t v x y hab, Real.exp_log (kernel_pos _ _ _)] at hl
    have hx' : w x / f x + kernel t v x / f x = 1 := by rw [← add_div, h₁', div_self h₁.ne']
    have hy' : w y / f y + kernel t v y / f y = 1 := by rw [← add_div, h₂', div_self h₂.ne']
    have hr := congrArg (fun z => a * z) hx'
    have hr' := congrArg (fun z => b * z) hy'
    replace hl := hl.trans (show _ ≤ (1:ℝ) by linarith)
    rw [div_le_one (Real.exp_pos _)] at hl
    rw [hw (a • x + b • y)]
    exact le_max_of_le_left (le_sub_iff_add_le.mpr (hl.trans h₄))
  constructor
  · intro x hx y hy a b ha hb hab
    exact (Real.exp_pos _).trans_le (bound hx hy ha hb hab)
  · intro x hx y hy a b ha hb hab
    have h := Real.log_le_log (Real.exp_pos _) (bound hx hy ha hb hab)
    rwa [Real.log_exp] at h

lemma excess_upper (hf : IsLaw f) (ho : OnCube f) (t : ℝ) (v : V n) :
    UpperSemicontinuous (excess f (tilt t v)) := by
  have he : excess f (tilt t v) = fun x => max (f x + -(kernel t v x)) 0 := by
    ext x
    rw [excess_kernel ho, sub_eq_add_neg]
  rw [he]
  exact (hf.upper.add (kernel_cont t v).neg.upperSemicontinuous).sup upperSemicontinuous_const


lemma excess_score {K : ℝ} (hs : Scalar K) (hK : 1 ≤ K)
    (hf : IsLaw f) (ho : OnCube f) (hm : 0 < mass (excess f (tilt t v)))
    (hz : Centered (excess f (tilt t v))) :
    0 ≤ traceScore (excess f (tilt t v)) := by
  let w := excess f (tilt t v)
  have hw : IsLaw (normalized w) :=
    law_normalize (fun _ => le_max_right _ _) (excess_upper hf ho t v)
      (excess_concave hf ho t v) hm
  have hwo : OnCube w := excess_off ho (rel_off _)
  have hv : OnCube (normalized w) := by intro x hx; simp [normalized, hwo x hx]
  have hc : mean (normalized w) = 0 := by
    ext i
    have hh : mean w i = 0 := congrFun hz i
    unfold mean normalized
    simp_rw [← mul_div_assoc, integral_div]
    unfold mean at hh
    rw [hh, zero_div, Pi.zero_apply]
  have he : traceScore (normalized w) = traceScore w / mass w := by
    unfold traceScore normalized
    simp_rw [← mul_div_assoc, integral_div]
  have hh := score_law hw hv
  rw [meanNorm, hc] at hh
  simp at hh
  change 0 ≤ traceScore w
  have h : 0 ≤ traceScore (normalized w) := (hs.nonneg hK hw hv).trans hh.symm.le
  rw [he] at h
  simpa using (le_div_iff₀ hm).mp h


end Linear
end Diagonal
