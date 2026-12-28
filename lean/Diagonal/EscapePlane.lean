-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapePrefix
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Direct fixed-dimensional density estimate without compactness.
For a linear form vanishing at z, the contribution of points where
f(x) is small relative to f(z) is absorbed by the midpoint substitution. -/

theorem midpoint_lower (hf : IsLaw f) (z x : V n) :
    f z * f x ≤ f ((1/2:ℝ) • (z+x)) ^ 2 := by
  rcases (hf.nonneg z).eq_or_lt with h | hz
  · rw [← h, zero_mul]; exact sq_nonneg _
  rcases (hf.nonneg x).eq_or_lt with h | hx
  · rw [← h, mul_zero]; exact sq_nonneg _
  rw [smul_add]
  have hp := hf.concave.1 hz hx (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hh := hf.concave.2 hz hx (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  apply (Real.log_le_log_iff (mul_pos hz hx) (pow_pos (show 0 < f ((1/2:ℝ) • z + (1/2:ℝ) • x) from hp) 2)).mp
  rw [Real.log_mul hz.ne' hx.ne', Real.log_pow]
  norm_num
  linarith

theorem half_integral (F : Density 2) (z : V 2) :
    (∫ x, F ((1/2:ℝ) • (z+x))) = 4 * ∫ x, F x := by
  rw [integral_add_left_eq_self (fun x => F ((1/2:ℝ) • x)) z,
    Measure.integral_comp_smul]
  norm_num [V]

theorem spread {f : Density 2} (hf : IsLaw f) (z : V 2) (D : V 2 → ℝ)
    (hm : ∀ x, D ((1/2:ℝ) • (z+x)) = D x / 2)
    {r : ℝ} (hr : 0 < r) (he : r ≤ ∫ x, D x ^ 2 * f x) :
    ∃ x, r / 2 ≤ D x ^ 2 ∧ f z / 4096 ≤ f x := by
  let F := fun x => D x ^ 2 * f x
  have hi : Integrable F := Integrable.of_integral_ne_zero (hr.trans_le he).ne'
  have hh := half_integral F z
  have hi' : Integrable (fun x => F ((1/2:ℝ) • (z+x))) :=
    Integrable.of_integral_ne_zero (hh.trans_ne (mul_pos (by norm_num) (hr.trans_le he)).ne')
  by_contra! hn
  have hpt (x : V 2) : F x ≤ r / 2 * f x + 1/16 * F ((1/2:ℝ) • (z+x)) := by
    rcases le_or_gt (r/2) (D x ^ 2) with hx | hx
    · have hd : f x ≤ f ((1/2:ℝ) • (z+x)) / 64 := by
        apply le_of_sq_le_sq _ (div_nonneg (hf.nonneg _) (by norm_num))
        linarith only [midpoint_lower hf z x, mul_le_mul_of_nonneg_right (hn x hx).le (hf.nonneg x)]
      unfold F
      rw [hm]
      linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (D x)),
        mul_nonneg hr.le (hf.nonneg x)]
    refine (mul_le_mul_of_nonneg_right hx.le (hf.nonneg x)).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hf.nonneg _))
  have h := integral_mono hi ((hf.integrable.const_mul (r/2)).add (hi'.const_mul (1/16))) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.integrable.const_mul _) (hi'.const_mul _),
    integral_const_mul, integral_const_mul, hf.mass, hh] at h
  change r ≤ ∫ x, F x at he
  linarith

def affineTest (a b c : ℝ) (x : V 2) : ℝ := a*x 0 + b*x 1 + c

theorem affine_second {f : Density 2} (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hp : Pair f ρ) (a b c : ℝ) :
    (1-ρ)/3 * (a^2 + b^2) ≤ ∫ x, affineTest a b c x ^ 2 * f x := by
  let v : V 2 := ![a,b]
  have hm : (∫ x, proj v x * f x) = 0 := by
    simp only [proj, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => (int_one hf hc hv i).const_mul (v i)]
    simp_rw [integral_const_mul]
    change (∑ i, v i * mean f i) = _
    simp [show mean f = 0 from hc]
  have hq := proj_avg hf hc hv v
  simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
  have he (x : V 2) : affineTest a b c x ^ 2 * f x =
      proj v x ^ 2 * f x + (2*c) * (proj v x * f x) + c^2 * f x := by
    simp [affineTest, proj, v, Fin.sum_univ_two]
    ring
  simp_rw [he]
  have hsum : Integrable (fun x => proj v x ^ 2 * f x + (2*c) * (proj v x * f x)) :=
    (int_proj_sq hf hc hv v).add ((int_proj hf hc hv v).const_mul _)
  rw [integral_add hsum (hf.integrable.const_mul _),
    integral_add (int_proj_sq hf hc hv v) ((int_proj hf hc hv v).const_mul _),
    integral_const_mul, integral_const_mul, hm, hf.mass]
  have h1 := hp 0 1 (by decide)
  have h2 := hp 1 0 (by decide)
  have hs : Real.sqrt ((1:ℝ)/3 * (1/3)) = 1/3 := Real.sqrt_mul_self (by norm_num)
  rw [hv, hv, hs] at h1 h2
  rw [hv, hv] at hq
  have bound (x : ℝ) (hx : |x| ≤ ρ * (1/3)) : -(ρ/6 * (a^2+b^2)) ≤ a*b*x := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ?_
    rw [abs_mul]
    have hl : 2 * |a| * |b| ≤ a^2+b^2 := by
      nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a|-|b|)]
    linarith only [mul_le_mul_of_nonneg_left hl hr]
  change (∫ x, proj v x ^ 2 * f x) = _ at hq
  linarith only [hq, bound _ h1, bound _ h2, sq_nonneg c]

def area (z x y : V 2) := (x 0-z 0)*(y 1-z 1) - (x 1-z 1)*(y 0-z 0)

theorem triangle_points {f : Density 2} (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : Pair f ρ) (z : V 2) :
    ∃ x y, f z / 4096 ≤ f x ∧ f z / 4096 ≤ f y ∧ (1-ρ)/6 ≤ |area z x y| := by
  have h0 : 0 < 1-ρ := by linarith
  obtain ⟨x, hx, hx'⟩ := spread hf z (affineTest 1 0 (-z 0))
    (by intro x; simp [affineTest]; ring) (by positivity)
    (affine_second hf hc hv hr.le hp 1 0 (-z 0))
  simp only [affineTest, one_pow, zero_mul, one_mul, add_zero] at hx
  let a := -(x 1-z 1)
  let b := x 0-z 0
  let c := -a*z 0 - b*z 1
  have hs : (1-ρ)/6 ≤ a^2+b^2 := by
    unfold a b
    linarith only [hx, sq_nonneg (x 1 - z 1)]
  have hs' : 0 < a^2+b^2 := by linarith
  obtain ⟨y, hy, hy'⟩ := spread hf z (affineTest a b c)
    (by intro y; simp [affineTest, c]; ring) (by positivity)
    (affine_second hf hc hv hr.le hp a b c)
  refine ⟨x, y, hx', hy', ?_⟩
  have he : affineTest a b c y = area z x y := by unfold affineTest area c a b; ring
  rw [he] at hy
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [hy, mul_le_mul_of_nonneg_left hs h0.le]


def sides (z x y : V 2) : V 2 →ₗ[ℝ] V 2 :=
  (!![x 0-z 0, y 0-z 0; x 1-z 1, y 1-z 1]).mulVecLin

def quarter : Set (V 2) := Icc (fun _ => 0) (fun _ => 1/2)

theorem quarter_volume (z x y : V 2) :
    volume.real (sides z x y '' quarter) = |area z x y| * (1/4) := by
  have hd : (sides z x y).det = area z x y := by
    simp [sides, Matrix.det_fin_two, area]
    ring
  rw [Measure.real_def, Measure.addHaar_image_linearMap, hd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hq : (volume quarter).toReal = 1/4 := by
    unfold quarter
    rw [Real.volume_Icc_pi_toReal (by intro i; norm_num)]
    norm_num [Fin.prod_univ_two]
  rw [hq]

theorem quarter_mem {s : Set (V 2)} (h : Convex ℝ s) {z x y : V 2}
    (hz : z ∈ s) (hx : x ∈ s) (hy : y ∈ s) {u : V 2} (hu : u ∈ quarter) :
    z + sides z x y u ∈ s := by
  have h0 (i : Fin 2) : 0 ≤ u i := hu.1 i
  have h1 (i : Fin 2) : u i ≤ 1/2 := hu.2 i
  have h2 := h hz hx (show 0 ≤ 1 - 2 * u 0 by linarith [h1 0])
    (show 0 ≤ 2 * u 0 by linarith [h0 0]) (by ring)
  have h3 := h hz hy (show 0 ≤ 1 - 2 * u 1 by linarith [h1 1])
    (show 0 ≤ 2 * u 1 by linarith [h0 1]) (by ring)
  have h4 := h h2 h3 (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  convert h4 using 1
  ext i
  fin_cases i <;> simp [sides, dotProduct, Fin.sum_univ_two] <;> ring

theorem plane_bound {f : Density 2} (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : Pair f ρ) (z : V 2) :
    f z ≤ 98304 / (1-ρ) := by
  have hpos : 0 < 1-ρ := by linarith
  rcases (hf.nonneg z).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  obtain ⟨x, y, hx, hy, ha⟩ := triangle_points hf hc hv hr hr' hp z
  let b := f z / 4096
  have hb : 0 < b := by unfold b; positivity
  let s := {w ∈ {w | 0 < f w} | Real.log b ≤ Real.log (f w)}
  have hs : Convex ℝ s := hf.concave.convex_ge (Real.log b)
  have hm (w : V 2) (hw : b ≤ f w) : w ∈ s := ⟨hb.trans_le hw, Real.log_le_log hb hw⟩
  have hzm := hm z (by unfold b; linarith)
  let S := sides z x y '' quarter
  have hS : IsCompact S := isCompact_Icc.image (sides z x y).continuous_of_finiteDimensional
  have h1 : (∫ _u in S, b) ≤ ∫ u in S, f (z+u) := by
    apply integral_mono_ae (integrableOn_const hS.measure_lt_top.ne)
      (hf.integrable.comp_add_left z).integrableOn
    filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
    obtain ⟨u, hu, rfl⟩ := hw
    have h2 := quarter_mem hs hzm (hm x hx) (hm y hy) hu
    exact (Real.log_le_log_iff hb h2.1).mp h2.2
  have h2 := h1.trans (setIntegral_le_integral (hf.integrable.comp_add_left z)
    (Eventually.of_forall fun u => hf.nonneg _))
  rw [integral_add_left_eq_self, hf.mass, setIntegral_const, smul_eq_mul] at h2
  unfold S at h2
  rw [quarter_volume] at h2
  rw [le_div_iff₀ hpos]
  have h3 := mul_le_mul_of_nonneg_right ha hb.le
  unfold b at *
  linarith only [h2, h3]

end Escape
end Diagonal
