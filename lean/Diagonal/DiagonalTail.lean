-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Criterion
public import Diagonal.LinearProduct
public import Diagonal.PathsSharp

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition

variable {n : ℕ} {u : V n}

theorem signed_sq (hu : Signed u) (hn : 0 < n) : ∑ i, u i ^ 2 = 1 := by
  have h (i : Fin n) : u i ^ 2 = 1 / (n:ℝ) := by
    rw [← sq_abs,hu, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem sharp_box (a : ℝ) :
    (∫ t, Real.exp (a*t) * Linear.box t) ≤ Real.exp (a^2/6) := by
  have he : Linear.box = Affinity.line := by
    ext t
    simp [Linear.box, Affinity.line, indicator,abs_le]
  rw [he]
  exact Paths.line_mgf a

theorem signed_mgf (hu : Signed u) (t : ℝ) :
    (∫ x, Real.exp (t * (∑ i, u i * x i)) * cube n x) ≤ Real.exp (t^2 / 6) := by
  have hsum : (∑ i, u i ^ 2) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      simp
    exact (signed_sq hu h).le
  have he (x : V n) : Real.exp (t * (∑ i, u i * x i)) =
      ∏ i, Real.exp ((t*u i) * x i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    simp only [mul_assoc]
  simp_rw [he]
  rw [Linear.box_eq (fun i y => Real.exp ((t*u i) * y))]
  calc
    _ ≤ ∏ i, Real.exp ((t*u i)^2 / 6) :=
      Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (Linear.box_exp _).1)
        (fun i _ => sharp_box _)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div]
      simp only [mul_pow, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg t) hsum) (by norm_num))

theorem cube_tail (hu : Signed u) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in {x : V n | a < |∑ i, u i * x i|}, cube n x) ≤ 2 * Real.exp (-(3/2)*a^2) := by
  let P := fun x : V n => ∑ i, u i * x i
  let Z := {x | a < |P x|}
  have hP : Continuous P := by unfold P; fun_prop
  have hm : MeasurableSet Z := measurableSet_lt measurable_const hP.abs.measurable
  let M := fun t : ℝ => fun x : V n => Real.exp (t * P x) * cube n x
  have hi (t : ℝ) : Integrable (M t) :=
    Linear.continuous_int (g := fun x => Real.exp (t*P x)) (by fun_prop)
      (cube_isLaw n).integrable cube_off_Q
  have hn (t : ℝ) (x : V n) : 0 ≤ M t x :=
    mul_nonneg (Real.exp_nonneg _) ((cube_isLaw n).nonneg _)
  have hb (x : V n) :
      Real.exp (3*a*a) * Z.indicator (cube n) x ≤ M (3*a) x + M (-(3*a)) x := by
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx]
      rcases lt_abs.mp (show a < |P x| from hx) with h | h
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith : 3*a*a ≤ 3*a*P x))
            ((cube_isLaw n).nonneg x)) (hn _ x)
      · exact le_add_of_nonneg_of_le (hn _ x)
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith : 3*a*a ≤ -(3*a)*P x))
            ((cube_isLaw n).nonneg x))
    rw [indicator_of_notMem hx,mul_zero]
    exact add_nonneg (hn _ x) (hn _ x)
  have h := integral_mono (((cube_isLaw n).integrable.indicator hm).const_mul (Real.exp (3*a*a)))
    ((hi (3*a)).add (hi (-(3*a)))) hb
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_indicator hm,integral_add (hi _) (hi _)] at h
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (3*a*a))).mp
  refine h.trans ((add_le_add (signed_mgf hu (3*a)) (signed_mgf hu (-(3*a)))).trans_eq ?_)
  rw [neg_sq, ← two_mul, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The factor 1/η in the omitted density changes the cube exponent
from −r² L to (1−r²)L. -/
theorem signed_tail : Tails := by
  intro n g hg hpos hsmall u hu r hr
  let L := Real.log (1 / tv g (cube n))
  let a := Real.sqrt ((2/3) * L)
  have hL : 0 < L := Real.log_pos (one_lt_one_div hpos hsmall)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  let S := {x | r < normalizedProj g u x}
  have he : S = {x : V n | r*a < |∑ i, u i * x i|} := by
    ext x
    exact lt_div_iff₀ ha
  have hm : MeasurableSet S := measurableSet_lt measurable_const (proj_continuous g u).measurable
  rw [omitted_event hg hm]
  have hbound (x : V n) : omitted g x ≤ cube n x / tv g (cube n) :=
    div_le_div_of_nonneg_right (max_le (sub_le_self _ (hg.nonneg x)) ((cube_isLaw n).nonneg x)) hpos.le
  calc
    _ ≤ ∫ x in S, cube n x / tv g (cube n) :=
      integral_mono (omitted_int hg).integrableOn
        ((cube_isLaw n).integrable.div_const _).integrableOn hbound
    _ ≤ 2 * Real.exp (-(3/2)*(r*a)^2) / tv g (cube n) := by
      rw [integral_div,he]
      exact div_le_div_of_nonneg_right (cube_tail hu (by nlinarith)) hpos.le
    _ = _ := by
      have hsq : a ^ 2 = (2/3)*L := Real.sq_sqrt (by positivity)
      change _ = 2 * Real.exp ((1-r^2)*L)
      rw [mul_pow,hsq,div_eq_mul_inv, mul_assoc, ← one_div (tv g (cube n)),
        ← Real.exp_log (by positivity : 0 < 1 / tv g (cube n)), ← Real.exp_add]
      change 2 * Real.exp (-(3/2) * (r^2 * (2/3*L)) + L) = _
      congr 2
      ring

end Transition
end Diagonal
