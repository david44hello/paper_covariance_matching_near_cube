-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeJoint
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Bound the unrestricted exponential section profiles by the midpoint
argument of §4, with a direct integration in the opposite tilt. -/

variable {g : ℝ → ℝ} {B p : ℝ} {μ : ℝ → Measure (V n)} {u : V n → ℝ}

def tilted (μ : ℝ → Measure (V n)) (u : V n → ℝ) (t : ℝ) :=
  ∫ x, Real.exp (u x) ∂μ t

/-- Prékopa for the tilted integrand and a bound on the *unconditional*
exponential moment. No pointwise estimate of the tilted profile. -/
structure Tilt (μ : ℝ → Measure (V n)) (u : V n → ℝ) (B : ℝ) : Prop where
  fiber : ∀ t, Integrable (fun x => Real.exp (u x)) (μ t)
  integrable : Integrable (tilted μ u)
  integral : (∫ t, tilted μ u t) ≤ B
  mid : ∀ t s, tilted μ u t * tilted μ u s ≤ tilted μ u ((t+s)/2) ^ 2

def tiltBound (B : ℝ) := (4 * B) ^ 3 * B

theorem tilted_nn (μ : ℝ → Measure (V n)) (u : V n → ℝ) (t : ℝ) :
    0 ≤ tilted μ u t := integral_nonneg fun _ => Real.exp_nonneg _

theorem opposite_tilt (h : Tilt μ u B) (h' : Tilt μ (-u) B)
    (hi : ∀ s, Integrable (fun _ => (1:ℝ)) (μ s))
    (hg : ∀ s, (∫ _x, (1:ℝ) ∂μ s) = g s) (M s : ℝ) :
    2 * M * g s ≤ M ^ 2 * tilted μ u s + tilted μ (-u) s := by
  have h1 := integral_mono ((hi s).const_mul (2*M))
    (((h.fiber s).const_mul (M^2)).add (h'.fiber s)) (by
      intro x
      simp only [Pi.add_apply, Pi.neg_apply, mul_one]
      apply le_of_mul_le_mul_right _ (Real.exp_pos (u x))
      rw [add_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
      nlinarith only [sq_nonneg (M * Real.exp (u x) - 1)])
  simp only [Pi.add_apply] at h1
  rw [integral_const_mul, hg, integral_add ((h.fiber s).const_mul _) (h'.fiber s),
    integral_const_mul] at h1
  exact h1

theorem tilt_bound (hB : 1 ≤ B) (ho : One g p B) (h : Tilt μ u B) (h' : Tilt μ (-u) B)
    (hi : ∀ s, Integrable (fun _ => (1:ℝ)) (μ s))
    (hg : ∀ s, (∫ _x, (1:ℝ) ∂μ s) = g s) (t : ℝ) :
    tilted μ u t ≤ tiltBound B := by
  let M := 4 * B
  have hb : 0 < B := by linarith
  have hm : 0 < M := by unfold M; positivity
  by_contra! ht
  change M ^ 3 * B < tilted μ u t at ht
  have hi' : Integrable g := Integrable.of_integral_ne_zero (ho.norm.trans_ne one_ne_zero)
  have hpt (s : ℝ) : M * g s ≤ tilted μ u ((t+s)/2) + tilted μ (-u) s := by
    rcases le_or_gt (M * g s) (tilted μ u ((t+s)/2)) with hh | hh
    · exact hh.trans (le_add_of_nonneg_right (tilted_nn _ _ _))
    have hs : M ^ 2 * tilted μ u s ≤ M * g s := by
      have hs1 := (mul_le_mul_of_nonneg_right ht.le (tilted_nn μ u s)).trans (h.mid t s)
      have hs2 := pow_le_pow_left₀ (tilted_nn _ _ _) hh.le 2
      have hs3 := mul_le_mul_of_nonneg_left (ho.bounded s) (ho.nn s)
      apply le_of_mul_le_mul_left _ (show 0 < M*B by positivity)
      linarith only [hs1, hs2, mul_le_mul_of_nonneg_left hs3 (sq_nonneg M)]
    linarith only [opposite_tilt h h' hi hg M s, hs, tilted_nn μ u ((t+s)/2)]
  obtain ⟨hm1, hm2⟩ := mid_integral h.integrable t
  have hh := integral_mono (hi'.const_mul M) (hm1.add h'.integrable) hpt
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, ho.norm, integral_add hm1 h'.integrable, hm2] at hh
  unfold M at hh
  linarith only [hh, hb, h.integral, h'.integral]

theorem exp_four (x : ℝ) : x ^ 4 ≤ 256 * (Real.exp x + Real.exp (-x)) := by
  have haux (t : ℝ) (h : 0 ≤ t) : t ^ 4 ≤ 256 * Real.exp t := by
    have h1 : t ≤ 4 * Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t/4)]
    have h2 := pow_le_pow_left₀ h h1 4
    rw [mul_pow, ← Real.exp_natCast_mul] at h2
    norm_num at h2
    rw [show 4 * (t / 4) = t by ring] at h2
    exact h2
  rcases le_total 0 x with hx | hx
  · linarith only [haux x hx, Real.exp_pos (-x)]
  have h := haux (-x) (neg_nonneg.mpr hx)
  linarith only [h, Real.exp_pos x]

def slope (B : ℝ) (v : V n) (x : V n) := proj v x / (B * Real.sqrt (len2 v))
def fourthBound (B : ℝ) := 512 * B ^ 4 * tiltBound B

/-- Disintegration only on coordinate events. Both signs of the normalized
linear tilt have small exponential moment when the operator norm is ≤1. -/
def Sections (f : Density n) (i : Fin n) (g : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ μ : ℝ → Measure (V n),
    (∀ φ : Density n, Measurable φ → Integrable (fun x => φ x * f x) →
      (∫ x in tail i, φ x * f x) = ∫ t in outer, ∫ x, φ x ∂μ t) ∧
    (∀ s, Integrable (fun _ => (1:ℝ)) (μ s)) ∧ (∀ s, (∫ _x, (1:ℝ) ∂μ s) = g s) ∧
    ∀ v : V n, 0 < len2 v → Tilt μ (slope B v) B

theorem fourth_profile (hB : 1 ≤ B) (ho : One g p B)
    {i : Fin n} (h : Sections f i g B) : FourthProfile f i g (fourthBound B) := by
  obtain ⟨μ, hμ, hi, hg, htilt⟩ := h
  refine ⟨μ, hμ, Eventually.of_forall fun t => ⟨hi t, hg t, fun v => ?_⟩⟩
  have hb : 0 < B := by linarith
  have ht : 0 < tiltBound B := by unfold tiltBound; positivity
  rcases (len2_nn v).eq_or_lt with hz | hv
  · have hv0 : v = 0 := by
      funext j
      have h1 : v j ^ 2 ≤ len2 v :=
        Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simp only [Pi.zero_apply]
      nlinarith
    subst v
    simp [proj, len2]
  let u := slope B v
  have h1 := htilt v hv
  have hn : len2 (-v) = len2 v := by simp [len2]
  have h2 : Tilt μ (-u) B := by
    have he : -u = slope B (-v) := by
      funext x
      simp [u, slope, hn, proj, Finset.sum_neg_distrib, neg_div]
    rw [he]
    exact htilt _ (hn.symm ▸ hv)
  have h3 := tilt_bound hB ho h1 h2 hi hg t
  have h4 := tilt_bound hB ho h2 (by rw [neg_neg]; exact h1) hi hg t
  let C := 256 * B ^ 4 * len2 v ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have he (x : V n) : proj v x ^ 4 ≤ C * (Real.exp (u x) + Real.exp ((-u) x)) := by
    have he1 : proj v x = u x * (B * Real.sqrt (len2 v)) :=
      (div_mul_cancel₀ _ (by positivity : B * Real.sqrt (len2 v) ≠ 0)).symm
    have he2 : Real.sqrt (len2 v) ^ 4 = len2 v ^ 2 := by
      rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hv.le]
    rw [he1, mul_pow, mul_pow, he2]
    simp only [Pi.neg_apply]
    unfold C
    linarith only [mul_le_mul_of_nonneg_right (exp_four (u x))
      (show 0 ≤ B ^ 4 * len2 v ^ 2 by positivity)]
  have heint : Integrable (fun x => Real.exp (u x) + Real.exp ((-u) x)) (μ t) :=
    (h1.fiber t).add (h2.fiber t)
  have hi4 : Integrable (fun x => proj v x ^ 4) (μ t) := by
    apply (heint.const_mul C).mono' (by apply Continuous.aestronglyMeasurable; unfold proj; fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ proj v x ^ 4)]
    exact he x
  refine ⟨?_, hi4, ?_⟩
  · apply ((hi t).add hi4).mono' (by apply Continuous.aestronglyMeasurable; unfold proj; fun_prop)
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (proj v x))]
    nlinarith only [sq_nonneg (proj v x ^ 2 - 1), sq_nonneg (proj v x)]
  have hle := integral_mono hi4 (heint.const_mul C) he
  rw [integral_const_mul, integral_add (h1.fiber t) (h2.fiber t)] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_left (add_le_add h3 h4) hC).trans_eq ?_)
  unfold C fourthBound
  ring

end Escape
end Diagonal
