-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLocal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

/-! A direct midpoint argument using shifted positive squares. Both
shifts have a large expectation wherever the unshifted second moment is
small. This avoids an exponential-tail input to the covariance bound. -/

theorem pick_pair {u : ℝ → ℝ} (hu : Integrable u) (hn : ∀ v, 0 ≤ u v)
    (hb : (∫ v, u v) ≤ 1) (t : ℝ) :
    ∃ v : ℝ, |v| ≤ 1/2 ∧ u v ≤ 4 ∧ u ((t+v)/2) ≤ 4 := by
  have hi : Integrable (fun v => u ((t+v)/2)) :=
    (hu.comp_div (by norm_num : (2:ℝ) ≠ 0)).comp_add_left t
  have hm : (∫ v, u ((t+v)/2)) = 2*(∫ v, u v) := by
    rw [integral_add_left_eq_self (fun x => u (x/2)) t, Measure.integral_comp_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2),smul_eq_mul]
  by_contra! h
  have hx : (∫ _v : ℝ in Icc (-(1/2):ℝ) (1/2), (4:ℝ)) ≤ ∫ v, u v+u ((t+v)/2) := by
    have hh : Integrable (fun v => u v+u ((t+v)/2)) := hu.add hi
    refine le_trans ?_ (setIntegral_le_integral hh (s := Icc (-(1/2):ℝ) (1/2))
      (Eventually.of_forall fun _ => add_nonneg (hn _) (hn _)))
    apply integral_mono_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne) hh.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    by_cases hy : u x ≤ 4
    · linarith [h x (abs_le.mpr hx) hy,hn x]
    linarith [hn ((t+x)/2)]
  rw [integral_add hu hi,hm,setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),
    smul_eq_mul] at hx
  linarith

def plus (a x : ℝ) := max (10+a*x) 0 ^ 2

theorem plus_mid (a x y : ℝ) :
    plus a x * plus a y ≤ plus a ((x+y)/2)^2 := by
  unfold plus
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  by_cases h1 : 0 ≤ 10+a*x
  · by_cases h2 : 0 ≤ 10+a*y
    · rw [max_eq_left h1,max_eq_left h2,max_eq_left (show 0 ≤ 10+a*((x+y)/2) by linarith)]
      linarith only [sq_nonneg (a*x-a*y)]
    rw [max_eq_right (le_of_not_ge h2),mul_zero]
    exact sq_nonneg _
  rw [max_eq_right (le_of_not_ge h1),zero_mul]
  exact sq_nonneg _

theorem plus_bounds {a : ℝ} (ha : a^2 = 1) (x : ℝ) :
    50 ≤ plus a x + x^2 ∧ plus a x ≤ 200 + 2*x^2 := by
  have he : (a*x)^2 = x^2 := by rw [mul_pow,ha,one_mul]
  unfold plus
  rcases le_total 0 (10+a*x) with h | h
  · rw [max_eq_left h]
    constructor <;> linarith only [he,sq_nonneg (a*x+5),sq_nonneg (a*x-10)]
  rw [max_eq_right h]
  constructor <;> nlinarith [sq_nonneg (a*x+10)]

variable {f : Density (n+1)} {i : Fin (n+1)} {v : V n} {t : ℝ}

theorem plus_integral (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (v : V n)
    (t : ℝ) {a : ℝ} (ha : a^2 = 1) :
    50 * marginal f i t ≤ profile f i v (plus a) t + profile f i v (fun x => x^2) t ∧
    profile f i v (plus a) t ≤ 200 * marginal f i t + 2 * profile f i v (fun x => x^2) t := by
  have hi : Integrable (sectionAt f i t) := by
    simpa using section_int hf ho i t (W := fun _ => 1) continuous_const
  have hj := section_int hf ho i t (W := fun y => plus a (L v y)) (by unfold plus L; fun_prop)
  have hk := section_int hf ho i t (W := fun y => L v y ^ 2) (by unfold L; fun_prop)
  unfold marginal profile
  constructor
  · rw [← integral_const_mul,← integral_add hj hk]
    apply integral_mono (hi.const_mul _) (hj.add hk)
    intro y
    simp only [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (plus_bounds ha _).1 (hf.nonneg _)
  rw [← integral_const_mul,← integral_const_mul (2:ℝ),
    ← integral_add (hi.const_mul _) (hk.const_mul _)]
  apply integral_mono hj ((hi.const_mul _).add (hk.const_mul _))
  intro y
  simp only [Pi.add_apply,← mul_assoc (2:ℝ),← add_mul]
  exact mul_le_mul_of_nonneg_right (plus_bounds ha _).2 (hf.nonneg _)

theorem section_square (hp : Prekopa) (hf : IsLaw f) (ho : OnCube f)
    (hu : ∀ t, |t| < 1 → marginal f i t ≤ 1)
    (hl : ∀ t, |t| ≤ 1/2 → 1/4 ≤ marginal f i t)
    (hv : avg f (embed i v) (fun x => x^2) ≤ 1) (ht : |t| < 1) :
    profile f i v (fun x => x^2) t ≤ 12000 := by
  let B := profile f i v (fun x => x^2)
  have he := profile_eval hf ho i v (show Continuous (fun x : ℝ => x^2) by fun_prop)
  have hb (x) : 0 ≤ B x := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (hf.nonneg _)
  obtain ⟨u,h1,h2,h3⟩ := pick_pair he.1 hb (he.2.le.trans hv) t
  have hm : |(t+u)/2| < 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_add_le t u]
  have h4 (a : ℝ) (ha : a^2 = 1) : profile f i v (plus a) t ≤ 6000 := by
    let A := profile f i v (plus a)
    have hc : Continuous (fun y => plus a (L v y)) := by unfold plus L; fun_prop
    have hmid : A t * A u ≤ A ((t+u)/2)^2 := by
      apply hp f hf ho i t u _ _ _ hc hc hc
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      intro x y
      have hx : L v (fun j => (x j+y j)/2) = (L v x+L v y)/2 := by
        simp only [L, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hx]
      exact plus_mid _ _ _
    have hn (x : ℝ) : 0 ≤ A x := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (hf.nonneg _)
    have h5 : 8 ≤ A u := by
      unfold A
      linarith only [(plus_integral hf ho i v u ha).1,h2,hl _ h1]
    have h6 : A ((t+u)/2) ≤ 208 := by
      unfold A
      linarith only [(plus_integral hf ho i v ((t+u)/2) ha).2,h3,hu _ hm]
    change A t ≤ _
    linarith only [mul_le_mul_of_nonneg_left h5 (hn t),hmid,pow_le_pow_left₀ (hn _) h6 2]
  have hi (a) := section_int hf ho i t (W := fun y => plus a (L v y)) (by unfold plus L; fun_prop)
  refine le_trans ?_ (show profile f i v (plus 1) t + profile f i v (plus (-1)) t ≤ 12000
    from by linarith only [h4 1 (by norm_num),h4 (-1) (by norm_num)])
  unfold profile
  rw [← integral_add (hi _) (hi _)]
  apply integral_mono (section_int hf ho i t (by unfold L; fun_prop)) ((hi _).add (hi _))
  intro y
  simp only [Pi.add_apply,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ sectionAt f i t y from hf.nonneg _)
  generalize L v y = x
  unfold plus
  simp only [one_mul,neg_one_mul]
  rcases le_total 0 x with h | h
  · rw [max_eq_left (show 0 ≤ 10+x by linarith)]
    nlinarith [sq_nonneg (max (10 + -x) 0)]
  rw [max_eq_left (show 0 ≤ 10 + -x by linarith)]
  nlinarith [sq_nonneg (max (10+x) 0)]

end Diagonal.Paths
