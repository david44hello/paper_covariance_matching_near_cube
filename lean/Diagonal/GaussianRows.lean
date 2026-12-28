-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EnvelopeGaussian
@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace Diagonal.GaussianRows

open ProbabilityTheory

/-! §15. These inequalities use the single-row estimate
`SingleRowBound`, proved for nonnegative tilt in `Mixture`. -/

variable {n k : ℕ} {t b : ℝ} {w : V k} {u : Fin k → V n} {p : V n}

/-- Probability weights permit both uniform rows and the compressed blocks. -/
def R (p : V n) (w : V k) (u : Fin k → V n) (g : V k) : ℝ :=
  ∑ i, Real.sqrt (p i) * |∑ j, w j * u j i * g j|

def tilt (t : ℝ) (a : Fin k) (g : V k) : ℝ :=
  Real.exp (-t * |g a|)

def rowSq (a : Fin k) (r : ℝ) (c : V k) : ℝ :=
  c a ^ 2 + r * (∑ j ∈ Finset.univ.erase a, c j ^ 2)

/-- The single-row Gaussian estimate, with distinguished coordinate `a`. -/
def SingleRowBound (t : ℝ) (a : Fin k) : Prop :=
  ∀ c : V k,
    (∫ g, |∑ j, c j * g j| * tilt t a g ∂normalVec k) ≤
      mStar t * Real.sqrt (rowSq a (mStar 0 / mStar t) c)

theorem mStar_nonneg (t : ℝ) : 0 ≤ mStar t :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

/-- Add twice the largest-weight bound to the squared-tail-mass bound. -/
theorem spectral_bound (a : Fin k) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, w j ≤ w a) (hs : ∑ j, w j ≤ 1) :
    rowSq a 3 w ≤ 1 := by
  have h₁ : (∑ j ∈ Finset.univ.erase a, w j ^ 2) ≤
      w a * ∑ j ∈ Finset.univ.erase a, w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (ha j) (hw j)
  have h₂ := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ.erase a) (f := w) (fun j _ => hw j)
  have h₃ := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hw j) hs 2
  rw [← Finset.add_sum_erase _ w (Finset.mem_univ a)] at h₃
  unfold rowSq
  linear_combination h₃ + 2 * h₁ + h₂

/-- Cauchy–Schwarz over the rows uses only the unit column lengths. -/
theorem rows_cauchy (a : Fin k) (w : V k) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i, 0 ≤ p i) (htot : ∑ i, p i = 1)
    (hu : ∀ j, ∑ i, u j i ^ 2 = 1) (h : rowSq a r w ≤ 1) :
    (∑ i, Real.sqrt (p i) * Real.sqrt (rowSq a r (fun j => w j * u j i))) ≤ 1 := by
  let d (i : Fin n) := rowSq a r (fun j => w j * u j i)
  have hd (i : Fin n) : 0 ≤ d i := by
    unfold d rowSq
    positivity
  have hs : ∑ i, d i ≤ 1 := by
    refine le_trans (le_of_eq ?_) h
    unfold d rowSq
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp only [mul_pow, ← Finset.mul_sum, hu, mul_one]
  have h2 : 2 * (∑ i, Real.sqrt (p i) * Real.sqrt (d i)) ≤ ∑ i, (p i + d i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith only [Real.sq_sqrt (hp i), Real.sq_sqrt (hd i),
      sq_nonneg (Real.sqrt (p i) - Real.sqrt (d i))]
  rw [Finset.sum_add_distrib, htot] at h2
  change (∑ i, Real.sqrt (p i) * Real.sqrt (d i)) ≤ 1
  linarith only [h2, hs]

theorem coord_integrable (a : Fin k) :
    Integrable (fun g : V k => g a) (normalVec k) :=
  integrable_eval (μ := fun _ : Fin k => gaussianReal 0 1)
    (i := a) IsGaussian.integrable_id

theorem coord_integral (a : Fin k) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ g, f (g a) ∂normalVec k) = ∫ x, f x ∂gaussianReal 0 1 :=
  integral_comp_eval (μ := fun _ : Fin k => gaussianReal 0 1)
    (i := a) (f := f) hf.aestronglyMeasurable

theorem tilt_integrable (a : Fin k) (ht : 0 ≤ t) {f : V k → ℝ}
    (hf : Integrable f (normalVec k)) :
    Integrable (fun g => f g * tilt t a g) (normalVec k) := by
  refine hf.mul_bdd (g := tilt t a) (c := 1)
    (show Continuous (tilt t a) by unfold tilt; fun_prop).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, tilt, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (abs_nonneg _))

/-- Sum the weighted single-row estimates and apply Cauchy–Schwarz. -/
theorem weighted_rows (a : Fin k) (ht : 0 ≤ t)
    (h : mStar 0 / 3 ≤ mStar t) (hrow : SingleRowBound t a)
    (hp : ∀ i, 0 ≤ p i) (htot : ∑ i, p i = 1)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, w j ≤ w a)
    (hs : ∑ j, w j ≤ 1) (hu : ∀ j, ∑ i, u j i ^ 2 = 1) :
    Integrable (fun g => R p w u g * tilt t a g) (normalVec k) ∧
    (∫ g, R p w u g * tilt t a g ∂normalVec k) ≤ mStar t := by
  have hm := mStar_nonneg t
  have hr : mStar 0 / mStar t ≤ 3 :=
    div_le_of_le_mul₀ hm (by norm_num) (by linarith only [h])
  have hq : rowSq a (mStar 0 / mStar t) w ≤ 1 := by
    refine le_trans ?_ (spectral_bound a hw ha hs)
    unfold rowSq
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (by positivity))
  let c (i : Fin n) : V k := fun j => w j * u j i
  let F (i : Fin n) (g : V k) := |∑ j, c i j * g j| * tilt t a g
  have hi (i : Fin n) : Integrable (F i) (normalVec k) := by
    have hl : Integrable (fun g : V k => ∑ j, c i j * g j) (normalVec k) :=
      integrable_finsetSum _ fun j _ => (coord_integrable j).const_mul (c i j)
    exact tilt_integrable a ht hl.abs
  have he (g : V k) :
      R p w u g * tilt t a g = ∑ i, Real.sqrt (p i) * F i g := by
    simp only [R, F, c, Finset.sum_mul, mul_assoc]
  simp_rw [he]
  have hi' (i : Fin n) := (hi i).const_mul (Real.sqrt (p i))
  refine ⟨integrable_finsetSum _ fun i _ => hi' i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  calc
    _ ≤ ∑ i, mStar t * (Real.sqrt (p i) *
        Real.sqrt (rowSq a (mStar 0 / mStar t) (c i))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hrow (c i)) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hm
        (rows_cauchy a w (div_nonneg (mStar_nonneg 0) hm) hp htot hu hq)

/-- The tangent inequality for the exponential at `x`, evaluated at `y`. -/
theorem tangent (t x y : ℝ) :
    Real.exp (-t * x) + t * (x * Real.exp (-t * x)) ≤
      Real.exp (-t * y) + t * (y * Real.exp (-t * x)) := by
  have h := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (-t * y - (-t * x))) (Real.exp_pos (-t * x)).le
  rw [← Real.exp_add, sub_add_cancel] at h
  linear_combination h

/-- Comparison with a specified maximal spectral coordinate. -/
theorem laplace_ge_Phi_of_max (a : Fin k) (hb : 0 ≤ b)
    (h : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    (hrow : SingleRowBound (b / (2 * Real.sqrt 3)) a)
    (hp : ∀ i, 0 ≤ p i) (htot : ∑ i, p i = 1)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, w j ≤ w a)
    (hs : ∑ j, w j ≤ 1) (hu : ∀ j, ∑ i, u j i ^ 2 = 1) :
    Phi b ≤ ∫ g, Real.exp (-(b / (2 * Real.sqrt 3)) * R p w u g)
      ∂normalVec k := by
  let t := b / (2 * Real.sqrt 3)
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨hR, hle⟩ := weighted_rows a ht h hrow hp htot hw ha hs hu
  have hX := tilt_integrable a ht (coord_integrable a).abs
  have hE : Integrable (tilt t a) (normalVec k) := by
    simpa only [one_mul] using tilt_integrable a ht (integrable_const (1 : ℝ))
  have hL : Integrable (fun g => Real.exp (-t * R p w u g)) (normalVec k) := by
    refine Envelope.bounded_integrable (by unfold R; fun_prop)
      (fun _ => (Real.exp_pos _).le) (fun g => Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (by unfold R; positivity)
  have hΦ : (∫ g, tilt t a g ∂normalVec k) = Phi b :=
    coord_integral a (fun x => Real.exp (-t * |x|)) (by fun_prop)
  have hm : (∫ g, |g a| * tilt t a g ∂normalVec k) = mStar t :=
    coord_integral a (fun x => |x| * Real.exp (-t * |x|)) (by fun_prop)
  have H := integral_mono (hE.add (hX.const_mul t)) (hL.add (hR.const_mul t))
    (fun g => tangent t |g a| (R p w u g))
  simp only [Pi.add_apply] at H
  rw [integral_add hE (hX.const_mul t), integral_add hL (hR.const_mul t),
    integral_const_mul, integral_const_mul, hΦ, hm] at H
  change Phi b ≤ ∫ g, Real.exp (-t * R p w u g) ∂normalVec k
  linarith only [H, mul_le_mul_of_nonneg_left hle ht]

/-- The Gaussian comparison for arbitrary ordering of the spectral weights. -/
theorem laplace_ge_Phi (hk : 0 < k) (hb : 0 ≤ b)
    (h : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    (hrow : ∀ a : Fin k, SingleRowBound (b / (2 * Real.sqrt 3)) a)
    (hp : ∀ i, 0 ≤ p i) (htot : ∑ i, p i = 1)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1)
    (hu : ∀ j, ∑ i, u j i ^ 2 = 1) :
    Phi b ≤ ∫ g, Real.exp (-(b / (2 * Real.sqrt 3)) * R p w u g)
      ∂normalVec k := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ w
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact laplace_ge_Phi_of_max a hb h (hrow a) hp htot hw
    (fun j => ha j (Finset.mem_univ j)) hs hu

end Diagonal.GaussianRows
