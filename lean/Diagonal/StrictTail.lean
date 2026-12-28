-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.StrictBox

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition

variable {n : ℕ} {u : V n} {g : Density n} {c L ε : ℝ}

def UniformExponent (ε c : ℝ) : Prop :=
  ∀ t : ℝ, ε ≤ |t| →
    (∫ x, Real.exp (t*x)*Linear.box x) ≤ Real.exp ((1-c)*t^2/6)

theorem improved_mgf (hu : Signed u) (hn : 0 < n) (h : UniformExponent ε c)
    {s : ℝ} (hs : ε * Real.sqrt n ≤ |s|) :
    (∫ x, Real.exp (s * (∑ i, u i * x i)) * cube n x) ≤
      Real.exp ((1-c)*s^2 / 6) := by
  have he (x : V n) : Real.exp (s * (∑ i, u i * x i)) =
      ∏ i, Real.exp ((s*u i) * x i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    simp only [mul_assoc]
  simp_rw [he]
  rw [Linear.box_eq (fun i y => Real.exp ((s*u i) * y))]
  calc
    _ ≤ ∏ i, Real.exp ((1-c)*(s*u i)^2 / 6) := by
      apply Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (Linear.box_exp _).1)
      intro i _
      apply h
      rw [abs_mul,hu,← mul_div_assoc,mul_one]
      exact (le_div_iff₀ (by positivity)).mpr hs
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.sum_div]
      simp only [mul_pow, ← Finset.mul_sum, signed_sq hu hn, mul_one]

/-- Two-sided Chernoff estimate with closed tails. -/
theorem improved_tail (hu : Signed u) (hn : 0 < n) (h : UniformExponent ε c)
    {s a : ℝ} (hs : ε * Real.sqrt n ≤ s) (hs' : 0 < s) :
    (∫ x in {x : V n | a ≤ |∑ i, u i * x i|}, cube n x) ≤
      2 * Real.exp ((1-c)*s^2/6 - s*a) := by
  let P := fun x : V n => ∑ i, u i * x i
  let Z := {x | a ≤ |P x|}
  have hP : Continuous P := by unfold P; fun_prop
  have hm : MeasurableSet Z := measurableSet_le measurable_const hP.abs.measurable
  let M := fun t : ℝ => fun x : V n => Real.exp (t * P x) * cube n x
  have hi (t : ℝ) : Integrable (M t) :=
    Linear.continuous_int (g := fun x => Real.exp (t*P x)) (by fun_prop)
      (cube_isLaw n).integrable cube_off_Q
  have hn' (t : ℝ) (x : V n) : 0 ≤ M t x :=
    mul_nonneg (Real.exp_nonneg _) ((cube_isLaw n).nonneg _)
  have hb (x : V n) :
      Real.exp (s*a) * Z.indicator (cube n) x ≤ M s x + M (-s) x := by
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx]
      rcases le_abs.mp (show a ≤ |P x| from hx) with hx | hx
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs'.le))
            ((cube_isLaw n).nonneg x)) (hn' _ x)
      · exact le_add_of_nonneg_of_le (hn' _ x)
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith : s*a ≤ -s*P x))
            ((cube_isLaw n).nonneg x))
    rw [indicator_of_notMem hx,mul_zero]
    exact add_nonneg (hn' _ x) (hn' _ x)
  have H := integral_mono (((cube_isLaw n).integrable.indicator hm).const_mul (Real.exp (s*a)))
    ((hi s).add (hi (-s))) hb
  simp only [Pi.add_apply] at H
  rw [integral_const_mul,integral_indicator hm,integral_add (hi _) (hi _)] at H
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (s*a))).mp
  have hp : ε * Real.sqrt n ≤ |s| := by rwa [abs_of_pos hs']
  refine H.trans ((add_le_add (improved_mgf hu hn h hp)
    (improved_mgf hu hn h (s := -s) (by rwa [abs_neg]))).trans_eq ?_)
  rw [neg_sq, ← two_mul,mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem improved_omission (hg : IsLaw g) (ht : 0 < tv g (cube n)) (hu : Signed u)
    (hn : 0 < n) (h : UniformExponent ε c) (hε : 0 < ε)
    (hL : L = Real.log (1 / tv g (cube n))) (hpos : 0 < L)
    (hr : ε^2 * n ≤ 6*L) :
    (∫ x in {x | 1-c/4 ≤ normalizedProj g u x}, omitted g x)
      ≤ 2 * Real.exp (-(c/2) * L) := by
  let b := Real.sqrt ((2/3)*L)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b^2 = (2/3)*L := Real.sq_sqrt (by positivity)
  have hs : ε * Real.sqrt n ≤ 3*b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hs' := improved_tail hu hn h (a := (1-c/4)*b) hs (by positivity)
  let S := {x | 1-c/4 ≤ normalizedProj g u x}
  have he : S = {x : V n | (1-c/4)*b ≤ |∑ i, u i * x i|} := by
    ext x
    exact (le_div_iff₀ (show 0 < Real.sqrt ((2/3) * Real.log (1 / tv g (cube n))) by
      rw [← hL]; exact hb)).trans (by rw [← hL]; rfl)
  have hbound (x : V n) : omitted g x ≤ cube n x / tv g (cube n) :=
    div_le_div_of_nonneg_right (max_le (sub_le_self _ (hg.nonneg x)) ((cube_isLaw n).nonneg x)) ht.le
  calc
    _ ≤ ∫ x in S, cube n x / tv g (cube n) :=
      integral_mono (omitted_int hg).integrableOn
        ((cube_isLaw n).integrable.div_const _).integrableOn hbound
    _ ≤ 2 * Real.exp ((1-c)*(3*b)^2/6 - 3*b*((1-c/4)*b)) / tv g (cube n) := by
      rw [integral_div,he]
      exact div_le_div_of_nonneg_right hs' ht.le
    _ = _ := by
      have hl : (tv g (cube n))⁻¹ = Real.exp L := by rw [hL,Real.exp_log (by positivity),one_div]
      rw [div_eq_mul_inv,hl,mul_assoc,← Real.exp_add]
      congr 2
      linear_combination (-3 / 2 - 3 * c / 4) * hb2


theorem high_log {a : ℕ → ℝ} (hs : small a) (h : ¬ moderate a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ Real.log (1 / a n) / n := by
  by_contra! hn
  apply h
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    filter_upwards [hs.1] with n h
    exact hx.trans_le (div_nonneg (Real.log_pos (one_lt_one_div h.1 h.2)).le (Nat.cast_nonneg n))
  · intro x hx
    exact hn x hx

theorem strict_tail : StrictTail := by
  intro f b hf A ha hbad u hu
  let g := reframe f A
  have hs := small_d hf
  obtain ⟨hg,hi⟩ := near_law hf ha
  have hm : ¬ moderate (eta g) := by
    intro h
    apply hbad
    refine CapScale.moderate_of_ratio hg h ?_
    have hr : ratio (eta g) (fun n => d (f n)) := ha
    unfold ratio at *
    simpa only [inv_div, inv_one] using hr.inv₀ one_ne_zero
  obtain ⟨δ,hδ,hfreq⟩ := high_log hg hm
  obtain ⟨c,hc,_,hc'⟩ := strict_box (show 0 < Real.sqrt (6*δ) by positivity)
  refine ⟨c/4, by positivity, ?_⟩
  have hlog := CapScale.log_inv_atTop hg
  have hbig := hlog.eventually (eventually_ge_atTop (2 * Real.log 4 / c))
  refine (hfreq.and_eventually (hbig.and (hi.and (hu.and
    (hg.1.and (eventually_gt_atTop 0)))))).mono ?_
  rintro n ⟨hδn,hb,⟨hg',hp⟩,hu',hsmall,hn⟩
  let L := Real.log (1 / eta g n)
  have hL : 0 < L := Real.log_pos (one_lt_one_div hsmall.1 hsmall.2)
  have hr : Real.sqrt (6*δ)^2 * n ≤ 6*L := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 6*δ)]
    have h' := (le_div_iff₀ (show (0:ℝ) < n by positivity)).mp hδn
    unfold L
    linarith only [h']
  have htail := improved_omission hg' hp hu' hn hc' (by positivity) (L := L) rfl hL hr
  have hb' : 2 * Real.log 4 / c ≤ L := hb
  have hex : 2 * Real.exp (-(c/2)*L) ≤ 1/2 := by
    have hle := (div_le_iff₀ hc).mp hb'
    have h1 := Real.exp_le_exp.mpr (by linarith : -(c/2)*L ≤ -Real.log 4)
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 4)] at h1
    linarith
  let S := {x | 1-c/4 ≤ normalizedProj (g n) (u n) x}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (proj_continuous _ _).measurable
  have he : {x | normalizedProj (g n) (u n) x < 1-c/4} = Sᶜ := by
    ext x
    simp only [S,mem_compl_iff,mem_ofPred_eq,not_le]
  have hadd := (integral_add_compl hS (omitted_int hg')).trans (omitted_mass hg' hp)
  change 1/2 ≤ ∫ x in {x | normalizedProj (g n) (u n) x < 1-c/4}, omitted (g n) x
  rw [he]
  have hx : (∫ x in S, omitted (g n) x) ≤ 1/2 := htail.trans hex
  change (∫ x in S, omitted (g n) x) + (∫ x in Sᶜ, omitted (g n) x) = 1 at hadd
  linarith only [hx,hadd]

end Transition
end Diagonal
