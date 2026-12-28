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

/-! Pure product estimates. Symmetrizing in one coordinate replaces
an exponential by cosh, which increases with absolute value. Thus
the uncentered second moment can only increase. -/

private lemma box_nonneg (x : ℝ) : 0 ≤ box x := by
  unfold box
  exact indicator_nonneg (fun _ _ => by norm_num) _

private lemma box_neg (x : ℝ) : box (-x) = box x := by
  simp [box, indicator, and_comm, neg_le]

private lemma int_box {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * box x) := by
  have he : (fun x => g x * box x) = (Icc (-1:ℝ) 1).indicator (fun x => g x * (1/2)) := by
    ext x
    simp [box, indicator, mul_ite]
  rw [he]
  exact ((hg.mul continuous_const).integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma box_mono {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x : ℝ, |x| ≤ 1 → g x ≤ h x) :
    (∫ y, g y * box y) ≤ ∫ y, h y * box y := by
  apply integral_mono (int_box hg) (int_box hh)
  intro y
  by_cases hy : |y| ≤ 1
  · exact mul_le_mul_of_nonneg_right (he y hy) (box_nonneg _)
  · have h' : y ∉ Icc (-1:ℝ) 1 := fun h => hy (abs_le.mpr h)
    simp [box, h']

lemma box_symm (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hneg : ∀ x, g (-x) = g x) :
    (∫ y, g y * Real.exp (a*y) * box y) = ∫ y, g y * Real.cosh (a*y) * box y := by
  have h1 : Continuous (fun y => g y * Real.exp (a*y)) := by fun_prop
  have h2 : Continuous (fun y => g y * Real.exp (-(a*y))) := by fun_prop
  have h := integral_neg_eq_self (fun y => g y * Real.exp (a*y) * box y) volume
  simp only [box_neg, hneg, mul_neg] at h
  have he (y : ℝ) : g y * Real.cosh (a*y) * box y =
      (g y * Real.exp (a*y) * box y + g y * Real.exp (-(a*y)) * box y) / 2 := by
    rw [Real.cosh_eq]
    ring
  simp_rw [he]
  rw [integral_div, integral_add (int_box h1) (int_box h2), h]
  ring

lemma box_exp (a : ℝ) :
    1 ≤ (∫ y, Real.exp (a*y) * box y) ∧
      (∫ y, Real.exp (a*y) * box y) ≤ Real.exp (a^2/2) := by
  have h := box_symm a (g := fun _ => 1) continuous_const (fun _ => rfl)
  simp only [one_mul] at h
  rw [h]
  have hc : Continuous (fun y => Real.cosh (a*y)) := by fun_prop
  constructor
  · exact box_one.symm.le.trans
      (box_mono continuous_const hc fun y _ => Real.one_le_cosh _)
  · have h' : (∫ y, (1:ℝ) * box y) = 1 := box_one
    simp only [one_mul] at h'
    apply (box_mono hc (continuous_const (y := Real.exp (a^2/2))) ?_).trans
    · rw [integral_const_mul, h', mul_one]
    intro y hy
    apply le_trans _ (Real.cosh_le_exp_half_sq a)
    rw [Real.cosh_le_cosh, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy

private lemma box_score (a : ℝ) :
    (∫ y, (1 - 3 * (y*y)) * Real.exp (a*y) * box y) ≤ 0 := by
  let g := fun y : ℝ => 1 - 3 * (y*y)
  let b := Real.sqrt (1/3)
  have hb : b^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hg : Continuous g := by unfold g; fun_prop
  rw [box_symm (g := g) a hg (by intro x; unfold g; ring)]
  have h : (∫ y, g y * box y) = 0 := by
    simp only [g, sub_mul, mul_assoc (3:ℝ)]
    rw [integral_sub (int_box continuous_const)
      ((int_box (show Continuous (fun y : ℝ => y*y) by fun_prop)).const_mul _),
      integral_const_mul (3:ℝ), box_one, box_sq]
    norm_num
  refine (box_mono (g := fun y => g y * Real.cosh (a*y))
    (h := fun y => Real.cosh (a*b) * g y) (by fun_prop) (by fun_prop) ?_).trans ?_
  · intro y _
    rw [mul_comm (Real.cosh (a*b))]
    rcases le_total (y^2) (b^2) with hl | hl
    · apply mul_le_mul_of_nonneg_left _ (by unfold g; nlinarith)
      rw [Real.cosh_le_cosh, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mp hl) (abs_nonneg _)
    · apply mul_le_mul_of_nonpos_left _ (by unfold g; nlinarith)
      rw [Real.cosh_le_cosh, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mp hl) (abs_nonneg _)
  · simp_rw [mul_assoc (Real.cosh (a*b)), integral_const_mul, h, mul_zero]
    exact le_rfl

lemma mgf_bounds (v : V n) :
    1 ≤ (∫ x, Real.exp (dot v x) * cube n x) ∧
      (∫ x, Real.exp (dot v x) * cube n x) ≤ Real.exp (dot v v / 2) := by
  have h := box_eq (fun i y => Real.exp (v i * y))
  simp only [dot, Real.exp_sum, Finset.sum_div] at *
  rw [h]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨one_le_mul_of_one_le_of_one_le (box_exp _).1 ih.1,
      mul_le_mul (by simpa [sq] using (box_exp (v i)).2) ih.2
        (zero_le_one.trans ih.1) (Real.exp_pos _).le⟩

private lemma one_score (v : V n) (i : Fin n) :
    (∫ x, (1 - 3 * (x i * x i)) * Real.exp (dot v x) * cube n x) ≤ 0 := by
  let g := fun (j : Fin n) (y : ℝ) =>
    (if j = i then 1 - 3 * (y*y) else 1) * Real.exp (v j * y)
  have h := box_eq g
  have he (x : V n) :
      (∏ j, g j (x j)) = (1 - 3 * (x i * x i)) * Real.exp (dot v x) := by
    simp only [g, Finset.prod_mul_distrib, dot, Real.exp_sum, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  simp_rw [he] at h
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply mul_nonpos_of_nonpos_of_nonneg
  · simpa [g] using box_score (v i)
  · apply Finset.prod_nonneg
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    simpa [g, hj'] using zero_le_one.trans (box_exp (v j)).1

lemma tilt_score (t : ℝ) (v : V n) : traceScore (tilt t v) ≤ 0 := by
  have he (x : V n) : score x * tilt t v x =
      Real.exp (-t) * ∑ i, (1 - 3 * (x i * x i)) * Real.exp (dot v x) * cube n x := by
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      score, tilt, relative, factor, dot, Real.exp_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hi (i : Fin n) :
      Integrable (fun x => (1 - 3 * (x i * x i)) * Real.exp (dot v x) * cube n x) := by
    apply continuous_int _ (cube_isLaw n).integrable (cube_off n)
    unfold dot
    fun_prop
  unfold traceScore
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (Finset.sum_nonpos fun i _ => one_score v i)


lemma tilt_mass_lb {t : ℝ} {v : V n} (hsmall : t^2 + dot v v ≤ 1) :
    1/3 ≤ mass (tilt t v) := by
  have ht : -t ≥ -1 := by rw [← len_sq] at hsmall; nlinarith [sq_nonneg (len v)]
  have h : 1/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  unfold mass tilt relative factor
  simp_rw [Real.exp_add, mul_assoc, integral_const_mul]
  exact (h.trans (Real.exp_le_exp.mpr ht)).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (mgf_bounds v).1)

lemma tilt_cost_le {t : ℝ} {v : V n} (hsmall : t^2 + dot v v ≤ 1) :
    cost (tilt t v) ≤ 9 * deviation (factor t v) := by
  let p := tilt t v
  have hm : 1/3 ≤ mass p := tilt_mass_lb hsmall
  have hp : 0 < mass p := by linarith
  have hn : IsLaw (normalized p) := law_tilt hp
  have ho : OnCube p := rel_off _
  have ho' : OnCube (normalized p) := by intro x hx; simp [normalized, ho x hx]
  have h1 : traceScore (normalized p) ≤ 0 := by
    unfold traceScore normalized
    simp_rw [← mul_div_assoc, integral_div]
    exact div_nonpos_of_nonpos_of_nonneg (tilt_score t v) hp.le
  have h2 := score_law hn ho'
  change traceScore (normalized p) = _ at h2
  have h3 : meanNorm (normalized p) ^ 2 = len (mean p)^2 / mass p ^ 2 := by
    have he (i : Fin n) : mean (normalized p) i = mean p i / mass p := by
      unfold mean normalized
      simp_rw [← mul_div_assoc, integral_div]
    rw [meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), len_sq]
    simp only [he, div_pow]
    simp [dot, pow_two, Finset.sum_div]
  have h4 : len (mean p)^2 ≤ deviation (factor t v) := by
    have hnn : 0 ≤ deviation (factor t v) :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) ((cube_isLaw n).nonneg x)
    rw [← Real.sq_sqrt hnn]
    apply pow_le_pow_left₀ (len_nonneg _) _ 2
    · apply len_le_of_unit _ (Real.sqrt_nonneg _)
      intro u hu
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact rel_proj (rel_int (factor_cont t v))
        (rel_int (((factor_cont t v).sub (continuous_const (y := (1:ℝ)))).pow 2)) hu
  change mass p * Z (normalized p) ≤ _
  have huu : Z (normalized p) ≤ 3 * (len (mean p)^2 / mass p ^ 2) := by linarith
  apply (mul_le_mul_of_nonneg_left huu hp.le).trans
  rw [show mass p * (3 * (len (mean p)^2 / mass p ^ 2)) = 3 * len (mean p)^2 / mass p
        by field_simp, div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hm ((sq_nonneg _).trans h4)]


end Linear
end Diagonal
