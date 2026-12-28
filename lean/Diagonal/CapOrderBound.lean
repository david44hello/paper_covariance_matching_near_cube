-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderMoment

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

theorem scalar_tail {w : ℝ} (hw : 2 ≤ w) (x : ℝ) :
    3*x^2-1 ≤ 48*w^2 + 12*Real.exp (-(2*w^2))*(Real.exp (w*x) + Real.exp (-w*x)) := by
  rcases le_total |x| (4*w) with h|h
  · have hx := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hx
    linarith [show 0 ≤ 12*Real.exp (-(2*w^2))*(Real.exp (w*x)+Real.exp (-w*x)) by positivity]
  have h1 : x^2 ≤ 4 * Real.exp |x| := by
    have he := Real.add_one_le_exp (|x|/2)
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |x|/2) (by linarith : |x|/2 ≤ Real.exp (|x|/2)) 2
    rw [div_pow, sq_abs, sq (Real.exp _), ← Real.exp_add, add_halves] at hh
    linarith
  have h2 : Real.exp |x| ≤ Real.exp (-(2*w^2))*(Real.exp (w*x) + Real.exp (-w*x)) := by
    calc
      _ ≤ Real.exp (-(2*w^2)+w*|x|) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hw) (abs_nonneg x)])
      _ ≤ _ := by
        rw [Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rcases le_total 0 x with h|h
        · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos h, mul_neg, neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
  linarith [sq_nonneg w]

theorem R_log (hn : 0 < n) {s p : ℝ} (hs : 0 < s) (hp : tail n s = p)
    (hp' : 0 < p) (hl : 4 ≤ Real.log (1/p)) :
    R n s ≤ 54 * entropyScale p := by
  let w := Real.sqrt (Real.log (1/p))
  have hw : 2 ≤ w := by unfold w; exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hw2 : w^2 = Real.log (1/p) := Real.sq_sqrt (by linarith)
  let c := 12*Real.exp (-(2*w^2))
  let E (z : ℝ) (x : V n) := Real.exp (z*diagProj x)*cube n x
  have hi (z) : Integrable (E z) :=
    Match.cube_product_int (g := fun x => Real.exp (z*diagProj x)) (by unfold diagProj; fun_prop)
  have hA := (cube_isLaw n).integrable.const_mul (48*w^2)
  have hB : Integrable (fun x => E w x + E (-w) x) := (hi _).add (hi _)
  have hC := hB.const_mul c
  let K := (twoCaps n s)ᶜ
  have hb : R n s ≤ ∫ x in K, (48*w^2)*cube n x + c*(E w x + E (-w) x) := by
    apply integral_mono (Envelope.cube_test
      (g:=fun x : V n => 3*diagProj x^2-1) (by unfold diagProj; fun_prop)).integrableOn
      (hA.add hC).integrableOn
    intro x
    change cube n x * _ ≤ 48*w^2*cube n x + c*(E w x + E (-w) x)
    unfold E c
    linarith only [mul_le_mul_of_nonneg_right (scalar_tail hw (diagProj x)) ((cube_isLaw n).nonneg x)]
  rw [integral_add hA.integrableOn hC.integrableOn, integral_const_mul, integral_const_mul,
    show (∫ x in K, cube n x) = p from (mass_cut hs).trans hp] at hb
  have hE (z) : (∫ x in K, E z x) ≤ Real.exp (z^2/2) :=
    (setIntegral_le_integral (hi z) (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos _).le ((cube_isLaw n).nonneg x))).trans (mgf_high hn z)
  rw [integral_add (hi w).integrableOn (hi (-w)).integrableOn] at hb
  have hsum := add_le_add (hE w) (hE (-w))
  rw [neg_sq] at hsum
  have he : c * (Real.exp (w^2/2) + Real.exp (w^2/2)) ≤ 24*p := by
    unfold c
    rw [← two_mul, show ∀ a b : ℝ, 12*a*(2*b) = 24*(a*b) by intros; ring, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hp', Real.log_exp, hw2, one_div, Real.log_inv]
    rw [one_div, Real.log_inv] at hl
    linarith
  unfold entropyScale
  rw [← hw2]
  linarith only [hb,he,mul_le_mul_of_nonneg_left hsum (by unfold c; positivity : 0 ≤ c),
    mul_le_mul_of_nonneg_left (show 4 ≤ w^2 by linarith) hp'.le]


structure Good (n : ℕ) (p s : ℝ) : Prop where
  dim : 6 ≤ n
  pos : 0 < p
  small : p < 1/2
  level : 0 < s
  mass : tail n s = p
  large : 10^6 ≤ depth n p
  close : order n p ≤ 1/10^12

variable {p s : ℝ}

theorem Good.nonneg (h : Good n p s) : 0 < order n p :=
  mul_pos h.pos (lt_of_lt_of_le (by norm_num) h.large)
theorem Good.negligible (h : Good n p s) : p * 10^6 ≤ order n p :=
  mul_le_mul_of_nonneg_left h.large h.pos.le

theorem Good.bound (h : Good n p s) :
    order n p / 3200 ≤ R n s ∧ R n s ≤ 162 * order n p ∧
    T n s ≤ 54 * order n p ∧ R n s ≤ 3 * T n s ∧
    covError (raw n s) ≤ 324 * order n p := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) h.dim
  have hl := h.large
  have ha := h.small
  have hp := h.pos
  have hs := h.level
  have hv := threshold_sq hn hs h.mass hp (by linarith)
  have hb : 3 ≤ s * Real.sqrt n :=
    (show (3:ℝ) ≤ s by nlinarith).trans (le_mul_of_one_le_right hs.le (show 1 ≤ Real.sqrt n by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)))
  obtain ⟨h1,h2,h3⟩ := comparison h.dim hs h.mass hb (by linarith)
  have ht : T n s ≤ 54 * order n p := by
    unfold order
    rw [mul_min_of_nonneg _ _ hp.le, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 54)]
    have hlog : 4 ≤ Real.log (1/p) := by
      linarith [show depth n p ≤ Real.log (1/p) from min_le_right _ _]
    exact le_min (by nlinarith [trace_upper hs h.mass, Nat.cast_nonneg (α:=ℝ) n])
      (h1.trans (R_log hn hs h.mass hp hlog))
  have hc : 0 ≤ covError (raw n s) := Real.sqrt_nonneg _
  refine ⟨?_, by linarith,ht,h2,by nlinarith⟩
  change p * depth n p / 3200 ≤ _
  linarith only [projection_lower hs h.mass, mul_le_mul_of_nonneg_left
    (show depth n p / 3200 ≤ 3*s^2-1 by linarith) hp.le]

theorem Good.loss (h : Good n p s) : order n p / 3200 ≤ defect (M n s) := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) h.dim
  have hl := h.bound.1
  rw [projection_eq hn h.level h.mass] at hl
  have hp := h.small
  have hd := nonneg_of_mul_nonneg_right
    ((by have := h.nonneg; positivity : 0 ≤ order n p / 3200).trans hl)
    (show 0 < 1-p by linarith)
  exact hl.trans (mul_le_of_le_one_left hd (by linarith [h.pos]))

open scoped Matrix.Norms.Frobenius in
theorem Good.expansion (h : Good n p s) :
    |G (raw n s) - T n s| ≤ 4*p + 10^6 * order n p ^ 2 := by
  have hp := h.pos
  have ha := h.small
  have hv := h.nonneg
  have hx := h.close
  have hc := h.bound.2.2.2.2
  have he : ‖M n s - 1‖^2 = covError (raw n s) ^ 2 := by
    rw [Envelope.frob_sq, covError, Real.sq_sqrt (by positivity)]
  have hf : ‖M n s - 1‖^2 ≤ (324 * order n p)^2 := by
    rw [he]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  have hM : (M n s).PosDef :=
    (caps_body n h.level).1.isLaw.cov_posDef.smul (by norm_num : (0:ℝ) < 3)
  have hdet := Envelope.log_error hM.posSemidef
    (hf.trans (by nlinarith [sq_nonneg (order n p),
      mul_le_mul_of_nonneg_right hx hv.le]))
  have ht := trace_eq h.level h.mass
  have ht' := h.bound
  have htr : 0 ≤ (1 - M n s).trace := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 1-p)
    rw [← ht]
    linarith [ht'.1,ht'.2.2.2.1]
  have hmax : (1 - M n s).trace ≤ 108 * order n p := by
    nlinarith [ht'.2.2.1]
  rw [← neg_sub 1 (M n s), trace_neg,abs_le] at hdet
  rw [← neg_sub 1 (M n s)] at hf
  have hlog : -2*p ≤ Real.log (1-p) := by
    have hz := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1-p)
    apply le_trans _ hz
    have hpn : 0 < 1-p := by linarith
    field_simp
    nlinarith
  have hlog' := Real.log_le_sub_one_of_pos (by linarith : 0 < 1-p)
  rw [gap_eq h.level h.mass (by linarith), abs_le]
  have hneg := mul_nonneg hp.le htr
  have hma := mul_le_mul_of_nonneg_left hmax hp.le
  have hm := mul_le_mul_of_nonneg_right h.negligible hv.le
  constructor <;> linarith only [hneg,hma,hm,hlog,hlog',hdet.1,hdet.2,ht,hf,
    sq_nonneg (order n p),hp]

theorem Good.gap (h : Good n p s) :
    order n p / 20000 ≤ G (raw n s) ∧ G (raw n s) ≤ 55 * order n p := by
  have hb := h.bound
  have he := abs_le.mp h.expansion
  have hx := mul_le_mul_of_nonneg_right h.close h.nonneg.le
  constructor <;> linarith only [he.1,he.2,hx,h.negligible,hb.1,hb.2.2.1,hb.2.2.2.1,h.nonneg]

end Diagonal.Transition.CapOrder
