-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeCondition
public import Diagonal.EscapeCost
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Quantitative stability of the conditioned law. We get the pair bound
entrywise, using only one-coordinate control of the outside second moment. -/

theorem half_mass (hf : IsLaw f) (he : escape f ≤ 1 / 2) :
    1 / 2 ≤ mass f (Q n) := by rw [mass_eq hf]; linarith

theorem keep_mean_sq (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (he : escape f ≤ 1 / 2) {L : ℝ} (hL : 0 ≤ L) (hd : Directional f L)
    (hs : total f ≤ 2 * escape f) :
    len2 (mean (keep f)) ≤ 16 * L * escape f ^ 2 := by
  have hp := half_mass hf he
  have hpp : 0 < mass f (Q n) := by linarith
  have h : mass f (Q n) ^ 2 * len2 (mean (keep f)) = len2 (moment f (Q n)ᶜ) := by
    unfold len2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_pow, keep_mean hf hc hv hpp, neg_sq]
  have h1 := outside_mean hf hc hv hL hd hs
  have h2 : 1 / 4 ≤ mass f (Q n) ^ 2 := by nlinarith
  linarith only [h1, h, mul_le_mul_of_nonneg_right h2 (len2_nn (mean (keep f)))]

theorem keep_m_Z (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (he : escape f ≤ 1 / 2) {L : ℝ} (hL : 1 ≤ L) (hd : Directional f L)
    (hs : total f ≤ 2 * escape f) (hi : IntervalScalar f) :
    Z (keep f) + meanNorm (keep f) ≤ 148 * L * escape f := by
  have h0 : 0 ≤ L := by linarith
  have he0 := escape_nn hf
  have hp := half_mass hf he
  have hp' : 0 < mass f (Q n) := by linarith
  have hm := keep_mean_sq hf hc hv he h0 hd hs
  have hnorm : meanNorm (keep f) ≤ 4 * L * escape f := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hm.trans ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (show L ≤ L ^ 2 by nlinarith) (sq_nonneg (escape f))]
  have ho := outside_cost hf hc hv h0 hd hi hs
  have hz : mass f (Q n) * Z (keep f) ≤ 72 * L * escape f := by
    rw [keep_Z hf hc hv hp']
    have h1 := mul_le_of_le_one_left (len2_nn (mean (keep f)))
      ((mass_eq hf).le.trans (sub_le_self _ he0))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he he0) h0
    linarith only [hm, ho, h1, h2]
  have hZ : Z (keep f) ≤ 144 * L * escape f := by
    apply le_of_mul_le_mul_left _ hp'
    linarith only [hz, mul_le_mul_of_nonneg_right hp (mul_nonneg h0 he0)]
  linarith


theorem mixed_outside (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 1 ≤ L) (hd : Directional f L) (i j : Fin n) :
    |mixed f (Q n)ᶜ i j| ≤ 2 * L * escape f := by
  have he0 := escape_nn hf
  have h0 : 0 ≤ L := by linarith
  have hb (k : Fin n) : sqMom f (Q n)ᶜ k ≤ 2 * L * escape f := by
    let z : Density n := fun x => x k ^ 2 * f x
    have hint : Integrable z := int_sq hc hv k
    have h1 : (∫ x in (Q n)ᶜ, z x) ≤
        ∫ x in (Q n)ᶜ, f x + (tail k).indicator z x := by
      apply integral_mono hint.integrableOn
        (hf.integrable.add (hint.indicator (measurableTail k))).integrableOn
      intro x
      change z x ≤ f x + (tail k).indicator z x
      by_cases hx : x ∈ tail k
      · simp only [indicator_of_mem hx]
        exact le_add_of_nonneg_left (hf.nonneg x)
      rw [indicator_of_notMem hx, add_zero]
      have hx' : |x k| ≤ 1 := le_of_not_gt hx
      exact mul_le_of_le_one_left (hf.nonneg x) (by
        nlinarith [sq_abs (x k), abs_nonneg (x k)])
    rw [integral_add hf.integrable.integrableOn (hint.indicator (measurableTail k)).integrableOn,
      integral_indicator (measurableTail k), Measure.restrict_restrict (measurableTail k),
      inter_eq_self_of_subset_left (tail_out k)] at h1
    change sqMom f (Q n)ᶜ k ≤ escape f + sqMom f (tail k) k at h1
    linarith only [h1, tail_sq hd k, mul_le_mul_of_nonneg_left (coord_le hf k) h0,
      mul_le_mul_of_nonneg_right hL he0]
  have h : (∫ x in (Q n)ᶜ, |x i * x j * f x|) ≤
      ∫ x in (Q n)ᶜ, (1 / 2) * ((x i ^ 2 * f x) + (x j ^ 2 * f x)) := by
    apply integral_mono (mixed_int hf hc hv i j).abs.integrableOn
      (((int_sq hc hv i).add (int_sq hc hv j)).const_mul (1 / 2)).integrableOn
    intro x
    simp only [Pi.add_apply, abs_mul, abs_of_nonneg (hf.nonneg x)]
    have h : 2 * |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    linarith only [mul_le_mul_of_nonneg_right h (hf.nonneg x)]
  rw [integral_const_mul, integral_add (int_sq hc hv i).integrableOn
    (int_sq hc hv j).integrableOn] at h
  refine abs_integral_le_integral_abs.trans (h.trans ?_)
  change (1 / 2) * (sqMom f (Q n)ᶜ i + sqMom f (Q n)ᶜ j) ≤ _
  linarith only [hb i, hb j]

theorem keep_cov_close (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (he : escape f ≤ 1 / 2) {L : ℝ} (hL : 1 ≤ L) (hd : Directional f L)
    (hs : total f ≤ 2 * escape f) (i j : Fin n) :
    |mass f (Q n) * cov (keep f) i j - cov f i j| ≤ 10 * L * escape f := by
  let m := mean (keep f)
  have he0 := escape_nn hf
  have hp := half_mass hf he
  have hp' : 0 < mass f (Q n) := by linarith
  have h0 : 0 ≤ L := by linarith
  have h1 (k : Fin n) : m k ^ 2 ≤ len2 m :=
    Finset.single_le_sum (f := fun i => m i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : |m i * m j| ≤ len2 m := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j), h1 i, h1 j]
  have h3 : |mass f (Q n) * m i * m j| ≤ 8 * L * escape f := by
    rw [mul_assoc, abs_mul, abs_of_pos hp']
    have h4 := mul_le_of_le_one_left (abs_nonneg (m i * m j))
      ((mass_eq hf).le.trans (sub_le_self _ he0))
    have h5 : len2 m ≤ _ := keep_mean_sq hf hc hv he h0 hd hs
    linarith only [h2, h4, h5, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he he0) h0]
  rw [keep_cov hf hc hv hp']
  have h4 := mixed_outside hf hc hv hL hd i j
  change |cov f i j - _ - mass f (Q n) * m i * m j - cov f i j| ≤ _
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith only [h3, h4]

theorem keep_pair (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {ρ L : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hpair : Pair f ρ)
    (he : escape f ≤ 1 / 2) (hL : 1 ≤ L) (hd : Directional f L)
    (hs : total f ≤ 2 * escape f) (hsmall : 10 * L * escape f ≤ (1 - ρ) / 12) :
    Pair (keep f) ((1 + ρ) / 2) := by
  let b := (1 - ρ) / 12
  let p := mass f (Q n)
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) (half_mass hf he)
  have hb : 0 < 1 / 3 - b := by unfold b; linarith
  have hcl (i j : Fin n) : |p * cov (keep f) i j - cov f i j| ≤ b :=
    (keep_cov_close hf hc hv he hL hd hs i j).trans hsmall
  have hv0 (i : Fin n) : 1 / 3 - b ≤ p * cov (keep f) i i := by
    have h := (abs_le.mp (hcl i i)).1
    rw [hv i] at h
    linarith
  intro i j hij
  have ht := hpair i j hij
  rw [hv i, hv j, show Real.sqrt ((1:ℝ)/3 * (1/3)) = 1/3 by
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 3)]] at ht
  have hu : p * |cov (keep f) i j| ≤ ρ / 3 + b := by
    rw [← abs_of_pos hp, ← abs_mul]
    have h := abs_le.mp (hcl i j)
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  have hroot : 1 / 3 - b ≤ p * Real.sqrt (cov (keep f) i i * cov (keep f) j j) := by
    have hprod := mul_le_mul (hv0 i) (hv0 j) hb.le (hb.le.trans (hv0 i))
    rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by linarith only [hprod])
  apply le_of_mul_le_mul_left _ hp
  refine hu.trans ?_
  have hm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ (1 + ρ) / 2 by positivity)
  have hb' : ρ / 3 + b ≤ (1 + ρ) / 2 * (1 / 3 - b) := by
    unfold b
    nlinarith [sq_nonneg (1 - ρ)]
  exact hb'.trans (hm.trans_eq (by ring))

end Escape
end Diagonal
