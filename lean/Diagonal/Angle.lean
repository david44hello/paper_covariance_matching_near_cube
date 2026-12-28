-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Contrast
public import Diagonal.MarkovSlice

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
variable {n : ℕ} {f : Density n} {i j : Fin n} {p : ℝ}

def residual (f : Density n) (i j : Fin n) (a : ℝ) (x : V n) :=
  (x - mean f) i - a * (x - mean f) j

theorem residual_moment (hf : IsLaw f) (i j : Fin n) (a : ℝ) :
    Integrable (fun x => residual f i j a x ^ 2 * f x) ∧
    (∫ x, residual f i j a x ^ 2 * f x) =
      cov f i i - 2 * a * cov f i j + a ^ 2 * cov f j j := by
  have h := LogConcaveEntropy278.Affine.integrable_shifted_mul
    hf.asLogLaw.law hf.asLogLaw.moments (mean f)
  let m (k l : Fin n) (x : V n) := (x - mean f) k * (x - mean f) l * f x
  have he : (fun x => residual f i j a x ^ 2 * f x) =
      fun x => m i i x - 2 * a * m i j x + a ^ 2 * m j j x := by
    funext x
    unfold residual m
    ring
  have hm (k l : Fin n) : Integrable (m k l) := h k l
  have hab := (hm i i).sub' ((hm i j).const_mul (2*a))
  rw [he]
  refine ⟨hab.add ((hm j j).const_mul (a^2)), ?_⟩
  rw [integral_add hab ((hm j j).const_mul (a^2)),
    integral_sub (hm i i) ((hm i j).const_mul (2*a)), integral_const_mul, integral_const_mul]
  rfl

theorem residual_optimal (hf : IsLaw f) (i j : Fin n) :
    (∫ x, residual f i j (cov f i j / cov f j j) x ^ 2 * f x) =
      deviation f i ^ 2 * angle f i j ^ 2 := by
  have hg := gamma_bounds hf i j
  have hh : 0 ≤ 1 - gamma f i j ^ 2 := by nlinarith [hg.1, hg.2]
  rw [(residual_moment hf _ _ _).2, angle, Real.sq_sqrt hh, gamma, div_pow, div_pow,
    sq_abs, mul_pow, dev_sq hf, dev_sq hf]
  have hi := coord_pos hf i
  have hj := coord_pos hf j
  field_simp
  ring

theorem small_slab (hf : IsLaw f) (ho : OnCube f) (hpeak : Peak f p)
    (hp : 0 < p) (hp' : p ≤ 1) (hij : i ≠ j) (a : ℝ) (hσ : deviation f i ≤ 1) :
    (∫ x in {x | |residual f i j a x| ≤ p * deviation f i / 2}, f x) ≤ 1 / 2 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he : residual f i j a =
        fun x => x i - (a * x j + (mean f i - a * mean f j)) := by
      ext x
      simp only [residual, Pi.sub_apply]
      ring
    rw [he]
    exact (MarkovSlice.slice_le hf ho hpeak hp hp' (dev_pos hf i) hσ hij
      a (mean f i - a * mean f j)).trans (by linarith)

/-- The lower estimate of Lemma 2.3, for any pair with the first standard
deviation at most one. -/
theorem angle_lower (hf : IsLaw f) (ho : OnCube f) (hpeak : Peak f p)
    (hp : 0 < p) (hp' : p ≤ 1) (hij : i ≠ j) (hσ : deviation f i ≤ 1) :
    p / Real.sqrt 8 ≤ angle f i j := by
  let a := cov f i j / cov f j j
  let t := p * deviation f i / 2
  let w := residual f i j a
  let S := {x | |w x| ≤ t}
  have hm : MeasurableSet S := by
    unfold S w residual
    exact measurableSet_le (by fun_prop) measurable_const
  have hs : (∫ x in S, f x) ≤ 1 / 2 := small_slab hf ho hpeak hp hp' hij a hσ
  have hv : 1 / 2 ≤ ∫ x in Sᶜ, f x := by
    linarith [(integral_add_compl hm hf.integrable).trans hf.mass]
  have hi : Integrable (fun x => w x ^ 2 * f x) := (residual_moment hf i j a).1
  have hw : t ^ 2 * (1/2) ≤ deviation f i ^ 2 * angle f i j ^ 2 := by
    calc
      _ ≤ t ^ 2 * (∫ x in Sᶜ, f x) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = ∫ x in Sᶜ, t ^ 2 * f x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in Sᶜ, w x ^ 2 * f x := by
        apply integral_mono_ae (hf.integrable.integrableOn.const_mul _) hi.integrableOn
        filter_upwards [ae_restrict_mem hm.compl] with x hx
        have hx' : t < |w x| := not_le.mp hx
        have ht : 0 < t := div_pos (mul_pos hp (dev_pos hf i)) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ ht.le hx'.le 2).trans_eq (sq_abs _)) (hf.nonneg x)
      _ ≤ ∫ x, w x ^ 2 * f x := setIntegral_le_integral hi
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x))
      _ = _ := residual_optimal hf i j
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (dev_pos hf i))).mp
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  unfold t angle at hw
  linarith only [hw]

end PeakProof
end Diagonal
