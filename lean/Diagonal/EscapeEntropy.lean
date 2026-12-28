-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeDet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! The entropy bound via a product density. We allow an arbitrarily small
positive increment of every tail scale. This covers zero-probability tails
without choosing logarithms on the complement of the support. -/

def excess (t : ℝ) := max (|t| - 1) 0
def penalty (a t : ℝ) := Real.log (2 + 2 * a) + excess t / a
def wing (a : ℝ) : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun t =>
    Real.exp (a⁻¹) * Real.exp (-a⁻¹ * t))

theorem wing_mass {a : ℝ} (ha : 0 < a) : (∫ t, wing a t) = a := by
  unfold wing
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha)), mul_one, Real.exp_neg]
  field_simp

theorem kernel_eq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.exp (-penalty a t) =
      ((Icc (-1 : ℝ) 1).indicator (fun _ => (1:ℝ)) t + wing a t + wing a (-t)) /
      (2 + 2 * a) := by
  unfold penalty
  rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
    ← div_eq_mul_inv]
  congr 1
  unfold wing excess
  by_cases ht : 1 < t
  · rw [indicator_of_notMem (show t ∉ Icc (-1 : ℝ) 1 from fun h => ht.not_ge h.2),
      indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht),
      indicator_of_notMem (show -t ∉ Ioi (1:ℝ) by simp; linarith), zero_add, add_zero,
      abs_of_pos (by linarith : 0 < t), max_eq_left (by linarith), ← Real.exp_add]
    congr 1
    ring
  by_cases hut : 1 < -t
  · rw [indicator_of_notMem (show t ∉ Icc (-1 : ℝ) 1 from fun h => by linarith [h.1]),
      indicator_of_notMem (show t ∉ Ioi (1:ℝ) from ht),
      indicator_of_mem (show -t ∈ Ioi (1:ℝ) from hut), zero_add, zero_add,
      abs_of_neg (by linarith : t < 0), max_eq_left (by linarith), ← Real.exp_add]
    congr 1
    ring
  have h : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [indicator_of_mem h, indicator_of_notMem (show t ∉ Ioi (1:ℝ) from ht),
    indicator_of_notMem (show -t ∉ Ioi (1:ℝ) from hut),
    max_eq_right (sub_nonpos.mpr (abs_le.mpr h))]
  simp

theorem kernel_mass {a : ℝ} (ha : 0 < a) :
    (∫ t, Real.exp (-penalty a t)) = 1 := by
  let u := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hu : (∫ t, u t) = 2 := by
    unfold u
    rw [integral_indicator_const _ measurableSet_Icc]
    norm_num [Real.volume_real_Icc]
  have hu' : Integrable u := Integrable.of_integral_ne_zero (by rw [hu]; norm_num)
  have hv' : Integrable (wing a) :=
    Integrable.of_integral_ne_zero ((wing_mass ha).trans_ne ha.ne')
  have hw : (∫ t, wing a (-t)) = a := (integral_neg_eq_self (wing a) volume).trans (wing_mass ha)
  have hw' : Integrable (fun t => wing a (-t)) :=
    Integrable.of_integral_ne_zero (hw.trans_ne ha.ne')
  have huv : Integrable (fun t => u t + wing a t) := hu'.add hv'
  simp_rw [kernel_eq ha]
  rw [integral_div, integral_add huv hw', integral_add hu' hv', hu, wing_mass ha, hw]
  field_simp
  ring

def price (a : V n) (x : V n) := ∑ i, penalty (a i) (x i)

theorem product_mass {a : V n} (ha : ∀ i, 0 < a i) :
    (∫ x, Real.exp (-price a x)) = 1 := by
  simp only [price, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin n => ℝ)
    (fun i t => Real.exp (-penalty (a i) t))]
  exact Finset.prod_eq_one fun i _ => kernel_mass (ha i)

theorem gibbs {u t : ℝ} (hu : 0 ≤ u) :
    - (u * Real.log u) ≤ t * u + Real.exp (-t) - u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [Real.exp_nonneg]
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-t)) hu)
  rw [Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp] at h
  have h' := mul_le_mul_of_nonneg_right h hu.le
  rw [sub_mul (Real.exp _ / u), div_mul_cancel₀ _ hu.ne'] at h'
  linarith

theorem gibbs_product (hf : IsLaw f) {a : V n} (ha : ∀ i, 0 < a i)
    (hint : Integrable (fun x => price a x * f x)) :
    entropy f ≤ ∫ x, price a x * f x := by
  have hg : Integrable (fun x => Real.exp (-price a x)) :=
    Integrable.of_integral_ne_zero ((product_mass ha).trans_ne one_ne_zero)
  have hsum : Integrable (fun x => price a x * f x + Real.exp (-price a x)) := hint.add hg
  have h := integral_mono hf.finiteEntropy.neg (hsum.sub hf.integrable)
    (fun x => gibbs (t := price a x) (hf.nonneg x))
  simp only [Pi.neg_apply, Pi.sub_apply] at h
  rw [integral_neg, integral_sub hsum hf.integrable, integral_add hint hg, product_mass ha,
    hf.mass, add_sub_cancel_right] at h
  exact h


def Overshoot (f : Density n) (L : ℝ) : Prop :=
  ∀ i : Fin n, (∫ x, excess (x i) * f x) ≤ L * coordEscape f i ^ 2

theorem excess_int (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (i : Fin n) :
    Integrable (fun x => excess (x i) * f x) := by
  have hs : Continuous (fun x : V n => excess (x i)) := by unfold excess; fun_prop
  apply (int_one hf hc hv i).abs.mono' (hs.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (sub_le_self _ zero_le_one) (abs_nonneg _))
    (abs_nonneg _)

theorem penalty_est (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 0 ≤ L) (hos : Overshoot f L) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    Integrable (fun x => penalty (coordEscape f i + s) (x i) * f x) ∧
    (∫ x, penalty (coordEscape f i + s) (x i) * f x) ≤
      Real.log 2 + (1 + L) * coordEscape f i + s := by
  let a := coordEscape f i + s
  have hi := coord_nn hf i
  have ha : 0 < a := add_pos_of_nonneg_of_pos hi hs
  have he (x : V n) : penalty (coordEscape f i + s) (x i) * f x =
      Real.log (2 + 2 * a) * f x + a⁻¹ * (excess (x i) * f x) := by
    unfold penalty a; ring
  simp_rw [he]
  have hu := hf.integrable.const_mul (Real.log (2+2*a))
  have hv' := (excess_int hf hc hv i).const_mul a⁻¹
  refine ⟨hu.add hv', ?_⟩
  rw [integral_add hu hv', integral_const_mul, integral_const_mul, hf.mass,
    show 2 + 2*a = 2*(1+a) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hb : a⁻¹ * (∫ x, excess (x i) * f x) ≤ L * coordEscape f i := by
    rw [inv_mul_le_iff₀ ha]
    exact (hos i).trans (by unfold a; nlinarith only [mul_nonneg (mul_nonneg hi hs.le) hL])
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+a by positivity)
  unfold a at *
  linarith

theorem entropy_est (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 0 ≤ L) (hos : Overshoot f L) :
    entropy f ≤ n * Real.log 2 + (1 + L) * total f := by
  have h (s : ℝ) (hs : 0 < s) :
      entropy f ≤ n * Real.log 2 + (1 + L) * total f + n * s := by
    let a := fun i => coordEscape f i + s
    have ha (i : Fin n) : 0 < a i := add_pos_of_nonneg_of_pos (coord_nn hf _) hs
    have hint : Integrable (fun x => price a x * f x) := by
      simp only [price, Finset.sum_mul]
      exact integrable_finsetSum _ fun i _ => (penalty_est hf hc hv hL hos hs i).1
    refine (gibbs_product hf ha hint).trans ?_
    simp only [price, Finset.sum_mul, a]
    rw [integral_finsetSum _ fun i _ => (penalty_est hf hc hv hL hos hs i).1]
    refine (Finset.sum_le_sum fun i _ => (penalty_est hf hc hv hL hos hs i).2).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [total]
  by_contra! ht
  let s := (entropy f - (n * Real.log 2 + (1 + L) * total f)) / ((n : ℝ) + 1)
  have hs : 0 < s := div_pos (sub_pos.mpr ht) (by positivity)
  have h' : s * ((n : ℝ) + 1) = entropy f - (n * Real.log 2 + (1 + L) * total f) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [h', hs, h s hs]

end Escape
end Diagonal
