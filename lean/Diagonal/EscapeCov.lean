-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeCondition
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Quadratic variance comparison. We use the Poincaré estimate from §10 on
the original law and the cube after applying Theorem 1.4 to the conditioned law. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def frob2 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2
def err (f : Density n) : Mat n := (3 : ℝ) • cov f - 1
def form (A : Mat n) (x : V n) := ∑ i, ∑ j, A i j * (x i * x j)
def avg (A : Mat n) (f : Density n) := ∑ i, ∑ j, A i j * cov f i j
def shift (A : Mat n) (f : Density n) (x : V n) := 3 * (form A x - avg A f)

/-- Operator norm at most b for a centered law. -/
def Op (f : Density n) (b : ℝ) : Prop :=
  ∀ v : V n, (∫ x, proj v x ^ 2 * f x) ≤ b * len2 v

/-- The quadratic-form consequence of Song--Zhang, Theorem 6.1.
The normalization includes the factor 3 in the quadratic test. -/
def Quadratic (f : Density n) (L : ℝ) : Prop :=
  ∀ A : Mat n, Integrable (fun x => shift A f x ^ 2 * f x) ∧
    (∫ x, shift A f x ^ 2 * f x) ≤ L * frob2 A

theorem cov_sq (f : Density n) : covError f ^ 2 = frob2 (err f) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem form_int (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (A : Mat n) :
    Integrable (fun x => form A x * f x) := by
  simp only [form, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  simpa only [mul_assoc] using (mixed_int hf hc hv i j).const_mul (A i j)

theorem form_avg (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (A : Mat n) :
    (∫ x, form A x * f x) = avg A f := by
  simp only [form, Finset.sum_mul, avg, cov, Matrix.of_apply, show mean f = 0 from hc,
    sub_zero, mul_assoc]
  have h (i j : Fin n) : Integrable (fun x => A i j * (x i * (x j * f x))) := by
    simpa only [mul_assoc] using (mixed_int hf hc hv i j).const_mul (A i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [integral_const_mul]

theorem shift_int (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (A : Mat n) :
    Integrable (fun x => shift A f x * f x) ∧ (∫ x, shift A f x * f x) = 0 := by
  have h (x : V n) : shift A f x * f x = 3 * (form A x * f x - avg A f * f x) := by
    unfold shift; ring
  simp_rw [h]
  constructor
  · exact ((form_int hf hc hv A).sub (hf.integrable.const_mul _)).const_mul _
  rw [integral_const_mul, integral_sub (form_int hf hc hv A) (hf.integrable.const_mul _),
    integral_const_mul, form_avg hf hc hv, hf.mass]
  ring

theorem shift_diff (f : Density n) (x : V n) :
    shift (err f) (cube n) x = shift (err f) f x + frob2 (err f) := by
  have h : 3 * avg (err f) f - 3 * avg (err f) (cube n) = frob2 (err f) := by
    unfold avg frob2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;>
      simp [err, cube_cov, hij] <;> ring
  unfold shift
  linarith

theorem comparison_point {a b F H K t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : H = F + K) :
    t * (K * (a + b) + 2 * (F * a - H * b)) ≤
    F ^ 2 * a + H ^ 2 * b + (t ^ 2 + t * K) * |a - b| := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    subst H
    nlinarith only [mul_nonneg (sq_nonneg (F - t)) (sub_nonneg.mpr h),
      mul_nonneg (sq_nonneg F) hb, mul_nonneg (sq_nonneg (F+K)) hb]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have he : F = H - K := by linarith
  rw [he]
  nlinarith only [mul_nonneg (sq_nonneg (H + t)) (sub_nonneg.mpr h),
    mul_nonneg (sq_nonneg H) ha, mul_nonneg (sq_nonneg (H-K)) ha]

theorem quadratic_comparison {g : Density n} {L K : ℝ} {F H : Density n}
    (hf : IsLaw f) (hg : IsLaw g) (hL : 0 < L) (hK : 0 ≤ K)
    (hd : ∀ x, H x = F x + K)
    (hF : Integrable (fun x => F x * f x)) (hH : Integrable (fun x => H x * g x))
    (hF0 : (∫ x, F x * f x) = 0) (hH0 : (∫ x, H x * g x) = 0)
    (hF2 : Integrable (fun x => F x ^ 2 * f x)) (hH2 : Integrable (fun x => H x ^ 2 * g x))
    (h1 : (∫ x, F x ^ 2 * f x) ≤ L * K) (h2 : (∫ x, H x ^ 2 * g x) ≤ L * K)
    (hsmall : tv f g ≤ 1 / 4) : K ≤ 8 * L * tv f g := by
  let t := 2 * L
  have hfg : Integrable (fun x => |f x - g x|) := (hf.integrable.sub hg.integrable).abs
  have ha : Integrable (fun x => K * (f x + g x)) := (hf.integrable.add hg.integrable).const_mul K
  have hb : Integrable (fun x => 2 * (F x * f x - H x * g x)) := (hF.sub hH).const_mul 2
  have hc := hfg.const_mul (t ^ 2 + t * K)
  have h := integral_mono ((ha.add hb).const_mul t) ((hF2.add hH2).add hc)
    (fun x => comparison_point (hf.nonneg x) (hg.nonneg x) (hd x))
  simp only [Pi.add_apply] at h
  have hsq : Integrable (fun x => F x ^ 2 * f x + H x ^ 2 * g x) := hF2.add hH2
  rw [integral_const_mul, integral_add ha hb, integral_const_mul, integral_const_mul,
    integral_add hf.integrable hg.integrable, integral_sub hF hH, hf.mass, hg.mass, hF0, hH0,
    integral_add hsq hc, integral_add hF2 hH2, integral_const_mul] at h
  have hs := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hL.le hK)
  apply le_of_mul_le_mul_left _ hL
  unfold t at h
  unfold tv at *
  linarith only [hs, h, h1, h2]

theorem cube_var (n : ℕ) : UnitVar (cube n) := by
  intro i; simp [cube_cov]

theorem cov_bound (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 0 < L) (hq : Quadratic f L) (hx : Quadratic (cube n) L)
    (hsmall : tv f (cube n) ≤ 1 / 4) :
    covError f ^ 2 ≤ 8 * L * tv f (cube n) := by
  rw [cov_sq]
  have h1 := shift_int hf hc hv (err f)
  have h2 := shift_int (cube_isLaw n) (cube_centered n) (cube_var n) (err f)
  have hk : 0 ≤ frob2 (err f) := (cov_sq f) ▸ sq_nonneg (covError f)
  exact quadratic_comparison hf (cube_isLaw n) hL hk
    (shift_diff f) h1.1 h2.1 h1.2 h2.2 (hq _).1 (hx _).1 (hq _).2 (hx _).2 hsmall

end Escape
end Diagonal
