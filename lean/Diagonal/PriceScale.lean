-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceTilt

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Tilt
variable {n : ℕ} {u : V n} {g : Fin n → ℝ → ℝ} {f : Density n}

def square (f : Density n) (g : Fin n → ℝ → ℝ) :=
  ∫ x, test g x ^ 2 ∂omittedLaw f

theorem projected_score (hL : 0 < L f) (u x : V n) :
    Real.sqrt (6 * L f) * |coord u x| = 2 * L f * normalizedProj f u x := by
  change _ = 2 * L f * (|coord u x| / Real.sqrt ((2/3) * L f))
  have hs : Real.sqrt (6 * L f) * Real.sqrt ((2/3) * L f) = 2 * L f := by
    rw [← Real.sqrt_mul (by positivity),show 6*L f*((2/3)*L f) = (2*L f)^2 by ring,
      Real.sqrt_sq (by positivity)]
  have h : 0 < Real.sqrt ((2/3)*L f) := by positivity
  rw [← hs,mul_assoc,mul_div_cancel₀ _ h.ne']

theorem proj_expected (hf : IsLaw f) (u : V n) :
    missingSecond f u - upperExcess f u ≤ (∫ x, normalizedProj f u x ∂omittedLaw f) := by
  have hc := proj_continuous f u
  rw [missingSecond,upperExcess,← integral_sub (omitted_test hf (g := fun x => normalizedProj f u x ^ 2) (hc.pow 2))
    (omitted_test hf (g := fun x => max (normalizedProj f u x ^ 2 - 1) 0) (by fun_prop))]
  refine integral_mono (omitted_test hf (by fun_prop)) (omitted_test hf hc) fun x => ?_
  have hn : 0 ≤ normalizedProj f u x := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rcases le_total (normalizedProj f u x) 1 with h|h
  · nlinarith [le_max_right (normalizedProj f u x ^ 2 - 1) 0]
  linarith only [h,le_max_left (normalizedProj f u x ^ 2 - 1) 0]

theorem square_bound (hf : IsLaw f) (ht : 0 < tv f (cube n)) (ht' : tv f (cube n) < 1)
    (hu : Signed u) (hn : 0 < n) (hg : ∀ i, Residual (g i)) :
    square f g / L f ≤ 128 * (2 * (1 - missingSecond f u + upperExcess f u) +
      36 * (L f / n) + 4 / L f) := by
  have hl := log_pos ht ht'
  have h := tilt_bound hf ht hu hn hg (Real.sqrt (6*L f))
  have hi := omitted_test hf (proj_continuous f u)
  have hj := omitted_test hf (g := fun x => test g x ^ 2) ((cont_test hg).pow 2)
  simp_rw [projected_score hl] at h
  rw [integral_add (hi.const_mul _) (hj.div_const _),integral_const_mul,integral_div,
    budget, show Real.sqrt (6*L f)^4 = (Real.sqrt (6*L f)^2)^2 by ring,
    Real.sq_sqrt (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left (proj_expected hf u) hl.le
  unfold square
  rw [div_le_iff₀ hl]
  rw [mul_assoc 128,add_mul, div_mul_cancel₀ _ hl.ne']
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,h']

variable {F : Family} {U : ∀ n, V n}

theorem negligible (hF : ∀ᶠ n in atTop, IsLaw (F n) ∧ 0 < eta F n)
    (ha : small (eta F)) (hm : moderate (eta F)) (hs : ∀ᶠ n in atTop, Signed (U n))
    (hc : concentrated F U) (G : ∀ n, Fin n → ℝ → ℝ) (hg : ∀ n i, Residual (G n i)) :
    Tendsto (fun n => square (F n) (G n) / L (F n)) atTop (𝓝 0) := by
  have htail : ∀ᶠ n in atTop, subgaussianTail (F n) (U n) := by
    filter_upwards [ha.1,hF,hs] with n hn hn' hs'
    exact signed_tail _ hn'.1 hn.1 hn.2 _ hs'
  have ho := overshoot hF htail ha.2
  have h2 := (concentration_iff hF ho).mpr hc
  have hlog : Tendsto (fun n => 4 / L (F n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (CapScale.log_inv_atTop ha)
  have hm' : Tendsto (fun n => L (F n) / n) atTop (𝓝 0) := hm
  have hlim := ((((h2.const_sub 1).add ho).const_mul 2).add
    (hm'.const_mul 36) |>.add hlog).const_mul 128
  norm_num only [sub_self,add_zero,mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [ha.1] with n hn
    exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (log_pos hn.1 hn.2).le
  filter_upwards [ha.1,hF,hs,eventually_gt_atTop 0] with n ha' hf hu hn
  exact square_bound hf.1 ha'.1 ha'.2 hu hn (hg n)

end Diagonal.Transition.Tilt
