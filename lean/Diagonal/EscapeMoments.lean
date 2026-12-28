-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapePartition
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Discarded trace. All moments on events here are *unnormalized*. -/

def len2 (v : V n) : ℝ := ∑ i, v i ^ 2
def proj (v x : V n) : ℝ := ∑ i, v i * x i
def mass (f : Density n) (s : Set (V n)) := ∫ x in s, f x
def moment (f : Density n) (s : Set (V n)) (j : Fin n) := ∫ x in s, x j * f x
def sqMom (f : Density n) (s : Set (V n)) (j : Fin n) := ∫ x in s, x j ^ 2 * f x
def cost (f : Density n) (s : Set (V n)) :=
  ∑ j, (3 * sqMom f s j - mass f s)

theorem len2_nn (v : V n) : 0 ≤ len2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem mass_nn (hf : IsLaw f) (s : Set (V n)) : 0 ≤ mass f s :=
  integral_nonneg hf.nonneg

theorem full_sq (hc : Centered f) (hv : UnitVar f) (j : Fin n) :
    (∫ x, x j ^ 2 * f x) = 1 / 3 := by
  simpa [cov, show mean f = 0 from hc, pow_two] using hv j

theorem int_sq (hc : Centered f) (hv : UnitVar f) (j : Fin n) :
    Integrable (fun x => x j ^ 2 * f x) :=
  Integrable.of_integral_ne_zero ((full_sq hc hv j).trans_ne (by norm_num))

theorem int_one (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (j : Fin n) :
    Integrable (fun x => x j * f x) := by
  apply (hf.integrable.add (int_sq hc hv j)).mono'
    ((measurable_pi_apply j).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x), Pi.add_apply]
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (show |x j| ≤ 1 + x j ^ 2 by nlinarith [sq_nonneg (|x j| - 1), sq_abs (x j)])
    (hf.nonneg x)

theorem int_proj (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (v : V n) :
    Integrable (fun x => proj v x * f x) := by
  simp only [proj, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => (int_one hf hc hv i).const_mul _

theorem int_proj_sq (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (v : V n) :
    Integrable (fun x => proj v x ^ 2 * f x) := by
  have hm : Continuous (fun x => proj v x ^ 2) := by unfold proj; fun_prop
  apply ((integrable_finsetSum Finset.univ (fun j _ => int_sq hc hv j)).const_mul
    (len2 v)).mono' (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x)),
    ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (hf.nonneg x)

theorem proj_moment (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (v : V n) (s : Set (V n)) :
    (∫ x in s, proj v x * f x) = proj v (moment f s) := by
  simp only [proj, Finset.sum_mul, mul_assoc, moment]
  rw [integral_finsetSum _ fun j _ => ((int_one hf hc hv j).const_mul (v j)).integrableOn]
  simp_rw [integral_const_mul]

theorem weighted_sq {μ : Measure (V n)} (hp : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {u : V n → ℝ} (h1 : Integrable (fun x => u x * f x) μ)
    (h2 : Integrable (fun x => u x ^ 2 * f x) μ) :
    (∫ x, u x * f x ∂μ) ^ 2 ≤ (∫ x, f x ∂μ) * ∫ x, u x ^ 2 * f x ∂μ := by
  let m := ∫ x, u x * f x ∂μ
  let p := ∫ x, f x ∂μ
  have hp0 : 0 ≤ p := integral_nonneg hn
  rcases hp0.eq_or_lt with h | h
  · have hz : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hn hp).mp h.symm
    have hz1 : (∫ x, u x * f x ∂μ) = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hz] with x hx; simp [hx])
    change _ ≤ p * _
    rw [← h, hz1]
    simp
  have hh := integral_mono (h1.const_mul (2 * p * m))
    ((h2.const_mul (p ^ 2)).add (hp.const_mul (m ^ 2)))
    (by
      intro x
      simp only [Pi.add_apply]
      nlinarith only [mul_nonneg (sq_nonneg (p * u x - m)) (hn x)])
  simp only [Pi.add_apply] at hh
  rw [integral_add (h2.const_mul _) (hp.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ h
  unfold m p at *
  nlinarith only [hh]

/-- Lemma 2.1, restricted to a single coordinate of a convex restriction.
It is stated before dividing by the mass and only for restrictions where
that coordinate is in the interval. -/
def IntervalScalar (f : Density n) : Prop :=
  ∀ (s : Set (V n)), MeasurableSet s → Convex ℝ s → ∀ j : Fin n, s ⊆ (tail j)ᶜ →
    mass f s * (3 * sqMom f s j - mass f s) ≤ 3 * moment f s j ^ 2

theorem scalar_algebra {p q z t a b : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z ≤ p) (ht : q ≤ t)
    (hb : b ^ 2 ≤ q * t) (hi : p * (3 * z - p) ≤ 3 * a ^ 2) :
    (p+q) * (3 * (z+t) - (p+q)) ≤ 6 * (a+b) ^ 2 + 12 * (p+q) * t := by
  have h1 : a ^ 2 ≤ 2 * (a+b) ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + 2*b)]
  nlinarith only [hi, h1, hb, mul_le_mul_of_nonneg_left hz hq,
    mul_le_mul_of_nonneg_left ht hp, mul_nonneg hq (hq.trans ht),
    mul_nonneg hp (hq.trans ht), sq_nonneg q]

theorem scalar (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (hi : IntervalScalar f)
    {s : Set (V n)} (hs : MeasurableSet s) (hconv : Convex ℝ s) (j : Fin n) :
    mass f s * (3 * sqMom f s j - mass f s) ≤
      6 * moment f s j ^ 2 + 12 * mass f s * sqMom f (tail j ∩ s) j := by
  let A := (tail j)ᶜ ∩ s
  let B := tail j ∩ s
  have hsplit (g : Density n) (hg : Integrable g) :
      (∫ x in s, g x) = (∫ x in A, g x) + ∫ x in B, g x := by
    have h := integral_add_compl (measurableTail j) (hg.integrableOn (s := s))
    rw [Measure.restrict_restrict (measurableTail j),
      Measure.restrict_restrict (measurableTail j).compl] at h
    exact h.symm.trans (add_comm _ _)
  have hAc : Convex ℝ A := by
    apply Convex.inter _ hconv
    intro x hx y hy u v hu hv huv
    change ¬ 1 < |(u • x + v • y) j|
    have hx' : |x j| ≤ 1 := le_of_not_gt hx
    have hy' : |y j| ≤ 1 := le_of_not_gt hy
    simp only [not_lt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    nlinarith [mul_le_mul_of_nonneg_left hx' hu, mul_le_mul_of_nonneg_left hy' hv]
  have hA : MeasurableSet A := (measurableTail j).compl.inter hs
  have hB : MeasurableSet B := (measurableTail j).inter hs
  have h1 : sqMom f A j ≤ mass f A := by
    apply integral_mono_ae (int_sq hc hv j).integrableOn hf.integrable.integrableOn
    filter_upwards [ae_restrict_mem hA] with x hx
    exact mul_le_of_le_one_left (hf.nonneg x) (by
      have h : |x j| ≤ 1 := le_of_not_gt hx.1
      nlinarith [sq_abs (x j), abs_nonneg (x j)])
  have h2 : mass f B ≤ sqMom f B j := by
    apply integral_mono_ae hf.integrable.integrableOn (int_sq hc hv j).integrableOn
    filter_upwards [ae_restrict_mem hB] with x hx
    exact le_mul_of_one_le_left (hf.nonneg x) (by
      have h : 1 < |x j| := hx.1
      nlinarith [sq_abs (x j)])
  have h3 : moment f B j ^ 2 ≤ mass f B * sqMom f B j :=
    weighted_sq hf.integrable.integrableOn hf.nonneg
      (int_one hf hc hv j).integrableOn (int_sq hc hv j).integrableOn
  unfold mass sqMom moment
  rw [hsplit _ hf.integrable, hsplit _ (int_sq hc hv j), hsplit _ (int_one hf hc hv j)]
  exact scalar_algebra (mass_nn hf A) (mass_nn hf B) h1 h2 h3
    (hi A hA hAc j inter_subset_left)

end Escape
end Diagonal
