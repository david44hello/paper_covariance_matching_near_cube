-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeProfile
public import Diagonal.EscapeCost
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Integration of the one-sided bounds, and the moment estimate for a
direction on an unrestricted coordinate tail. -/

variable {p B : ℝ} {g : ℝ → ℝ}

theorem kernel_mass_outer {a : ℝ} (ha : 0 < a) :
    (∫ t in outer, kernel a t) = 2 * a := by
  have he : (∫ t, kernel a t) = 2 + 2*a := by
    have h := kernel_mass ha
    have h1 (t : ℝ) : Real.exp (-penalty a t) = kernel a t / (2 + 2*a) := by
      unfold penalty kernel
      rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
        ← div_eq_mul_inv]
    simp_rw [h1] at h
    rw [integral_div, div_eq_iff (by positivity), one_mul] at h
    exact h
  have hi : Integrable (kernel a) := Integrable.of_integral_ne_zero (by rw [he]; positivity)
  have hs : outerᶜ = Icc (-1 : ℝ) 1 := by ext x; simp [outer, abs_le]
  have hin : (∫ t in outerᶜ, kernel a t) = 2 := by
    rw [hs]
    have h1 : (∫ t in Icc (-1 : ℝ) 1, kernel a t) = ∫ _t in Icc (-1 : ℝ) 1, (1:ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [kernel, excess, max_eq_right (sub_nonpos.mpr (abs_le.mpr ht))]
    rw [h1, setIntegral_const]
    norm_num [Real.volume_real_Icc]
  linarith only [integral_add_compl measurable_outer hi, hin, he]

theorem kernel_int_outer {a : ℝ} (ha : 0 < a) :
    IntegrableOn (kernel a) outer :=
  Integrable.of_integral_ne_zero ((kernel_mass_outer ha).trans_ne (by positivity))

theorem kernel_nn (a t : ℝ) : 0 ≤ kernel a t := (Real.exp_pos _).le

theorem kernel_sq (a t : ℝ) : kernel (2*a) t ^ 2 = kernel a t := by
  unfold kernel
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem excess_kernel {a : ℝ} (ha : 0 < a) (t : ℝ) :
    excess t * kernel a t ≤ 2 * a * kernel (2 * a) t := by
  have hp : 0 < 2 * a := by positivity
  have he := Real.add_one_le_exp (excess t / (2*a))
  have h1 : excess t ≤ 2*a * Real.exp (excess t / (2*a)) :=
    (div_le_iff₀' hp).mp (by linarith)
  refine (mul_le_mul_of_nonneg_right h1 (kernel_nn a t)).trans_eq ?_
  rw [mul_assoc, kernel, kernel, ← Real.exp_add]
  congr 2
  ring

theorem tail_zero (hf : IsLaw f) {i : Fin n} (hz : coordEscape f i = 0)
    (u : Density n) : (∫ x in tail i, u x * f x) = 0 := by
  have h : f =ᵐ[volume.restrict (tail i)] 0 :=
    (integral_eq_zero_iff_of_nonneg hf.nonneg hf.integrable.integrableOn).mp hz
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  simp [hx]

/-- Projection formula only, no tail bound. -/
def Coord (f : Density n) (i : Fin n) (g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Measurable φ → (∫ x, φ (x i) * f x) = ∫ t, φ t * g t

def excessConst (B : ℝ) := 8 * height B * width B ^ 2

theorem overshoot_one (hf : IsLaw f) (hB : 1 ≤ B) (i : Fin n)
    (h : One g (coordEscape f i) B) (hm : Coord f i g) :
    (∫ x, excess (x i) * f x) ≤ excessConst B * coordEscape f i ^ 2 := by
  have he (t : ℝ) : excess t * g t = outer.indicator (fun t => excess t * g t) t := by
    by_cases ht : t ∈ outer
    · rw [indicator_of_mem ht]
    rw [indicator_of_notMem ht, excess, max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)), zero_mul]
  rcases (coord_nn hf i).eq_or_lt with hz | hp
  · have he' (x : V n) : excess (x i) * f x =
        (tail i).indicator (fun x => excess (x i) * f x) x := by
      by_cases hx : x ∈ tail i
      · rw [indicator_of_mem hx]
      rw [indicator_of_notMem hx, excess, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), zero_mul]
    have hfun : (fun x => excess (x i) * f x) = (tail i).indicator (fun x => excess (x i) * f x) :=
      funext he'
    rw [hfun, integral_indicator (measurableTail i), tail_zero hf hz.symm (fun x => excess (x i))]
    simp [← hz]
  let a := width B * coordEscape f i
  have ha : 0 < a := mul_pos (width_pos hB) hp
  have hh := height_pos hB
  have heq : (fun t => excess t * g t) = outer.indicator (fun t => excess t * g t) := funext he
  rw [hm excess (by unfold excess; fun_prop), heq, integral_indicator measurable_outer]
  have h1 : (∫ t in outer, excess t * g t) ≤
      ∫ t in outer, (height B * (2*a)) * kernel (2*a) t := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun t => mul_nonneg (le_max_right _ _) (h.nn t))
      ((kernel_int_outer (by positivity : 0 < 2*a)).const_mul _)
    filter_upwards with t
    have h2 := mul_le_mul_of_nonneg_left (h.tail_bound hp hB t)
      (show 0 ≤ excess t from le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_left (excess_kernel ha t) hh.le
    change excess t * g t ≤ height B * (2*a) * kernel (2*a) t
    change excess t * g t ≤ excess t * (height B * kernel a t) at h2
    linarith only [h2, h3]
  rw [integral_const_mul, kernel_mass_outer (by positivity)] at h1
  exact h1.trans_eq (by unfold excessConst a; ring)

/-- A section on the real line with coordinate i fixed. μ is the unnormalized
transverse law (on the full space, so this works also when n=1). The only
estimate here is for the fourth moment on a single section. -/
def FourthProfile (f : Density n) (i : Fin n) (g : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ μ : ℝ → Measure (V n),
    (∀ φ : Density n, Measurable φ → Integrable (fun x => φ x * f x) →
      (∫ x in tail i, φ x * f x) = ∫ t in outer, ∫ x, φ x ∂μ t) ∧
    ∀ᵐ t ∂volume, Integrable (fun _ => (1:ℝ)) (μ t) ∧ (∫ _x, (1:ℝ) ∂μ t) = g t ∧
      ∀ v : V n, Integrable (fun x => proj v x ^ 2) (μ t) ∧
        Integrable (fun x => proj v x ^ 4) (μ t) ∧
        (∫ x, proj v x ^ 4 ∂μ t) ≤ B * len2 v ^ 2

def dirConst (B D : ℝ) := Real.sqrt (height B * D) * (4 * width B)

theorem directional_one (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (hB : 1 ≤ B) (i : Fin n)
    (h : One g (coordEscape f i) B) {D : ℝ} (hD : 0 < D) (h4 : FourthProfile f i g D) (v : V n) :
    (∫ x in tail i, proj v x ^ 2 * f x) ≤ dirConst B D * coordEscape f i * len2 v := by
  rcases (coord_nn hf i).eq_or_lt with hz | hp
  · rw [tail_zero hf hz.symm (fun x => proj v x ^ 2), ← hz]; simp
  let a := width B * coordEscape f i
  have ha : 0 < a := mul_pos (width_pos hB) hp
  have hh := height_pos hB
  have hn := len2_nn v
  obtain ⟨μ, hμ, hw⟩ := h4
  rw [hμ (fun x => proj v x ^ 2) (by unfold proj; fun_prop) (int_proj_sq hf hc hv v)]
  let M := Real.sqrt (height B * D) * len2 v
  have h1 : (∫ t in outer, ∫ x, proj v x ^ 2 ∂μ t) ≤ ∫ t in outer, M * kernel (2*a) t := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _)
      ((kernel_int_outer (by positivity : 0 < 2*a)).const_mul M)
    filter_upwards [ae_restrict_of_ae hw] with t ht
    have hμ' := ht.1
    obtain ⟨h2,h4',h4b⟩ := ht.2.2 v
    have h4'' : Integrable (fun x => (proj v x ^ 2) ^ 2 * (1:ℝ)) (μ t) := by
      simpa only [mul_one, ← pow_mul] using h4'
    have hw' := weighted_sq hμ' (fun _ => zero_le_one)
      (u := fun x => proj v x ^ 2) (by simpa only [mul_one] using h2) h4''
    simp only [mul_one, ← pow_mul, ht.2.1] at hw'
    change (∫ x, proj v x ^ 2 ∂μ t) ≤ M * kernel (2*a) t
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn) (kernel_nn _ _))
    have h3 : g t ≤ height B * kernel a t := h.tail_bound hp hB t
    refine hw'.trans ((mul_le_mul_of_nonneg_left h4b (h.nn t)).trans ?_)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ D * len2 v ^ 2)).trans_eq ?_
    rw [mul_pow, mul_pow, kernel_sq, Real.sq_sqrt (by positivity)]
    ring
  rw [integral_const_mul, kernel_mass_outer (by positivity)] at h1
  exact h1.trans_eq (by unfold M dirConst a; ring)

end Escape
end Diagonal
