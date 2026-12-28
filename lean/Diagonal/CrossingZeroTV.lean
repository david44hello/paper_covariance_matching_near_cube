-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingZeroBound
public import Diagonal.CrossingRoot
public import Diagonal.CapOrderSelect

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat integral_mul_transform)
namespace Local

/-- The inverse frame is just as close in total variation. -/
theorem tv_inverse (A : Frame n) :
    tv (cube n) (reference A.symm) = tv (cube n) (reference A) := by
  rw [← Match.tv_pull A, ← reference_transform]
  simp only [tv,abs_sub_comm (cube n _)]

theorem occ_loss (A : Frame n) :
    1 - hit (Envelope.identityFrame n) A ≤ tv (cube n) (reference A) := by
  have h := (ref_hits (Envelope.identityFrame n) A).2
  rw [Envelope.identity_ref] at h
  have he := mul_le_of_le_one_left (hit_mem (Envelope.identityFrame n) A).1
    (min_le_right (volume.real (A '' Q n) / volume.real (Envelope.identityFrame n '' Q n)) 1)
  linarith only [h,he]

theorem avg_act (A : Frame n) (g : Density n) :
    (∫ x, g x * reference A x) = avg (fun x => g (A x)) := by
  rw [reference_transform,integral_mul_transform]
  simp [avg]

theorem int_ref (A : Frame n) {g : Density n} (hg : Continuous g) :
    Integrable (fun x => g x * reference A x) := by
  let S := A '' Q n
  have hc : IsCompact S := (Q_body n).1.image A.toContinuousLinearEquiv.continuous
  have hi : IntegrableOn (fun x => g x * (volume.real S)⁻¹) S :=
    (hg.mul continuous_const).continuousOn.integrableOn_compact hc
  exact (hi.integrable_indicator hc.measurableSet).congr (Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [reference,uniform,show A '' Q n = S by rfl,hx])

/-- Elementary uniform fourth moment from the product exponential estimate. -/
def fourthC : ℝ := 48 * Real.exp (1/2)
theorem fourth_pos : 0 < fourthC := by unfold fourthC; positivity

theorem fourth (v : V n) (hu : energy v = 1) :
    avg (fun x => (v ⬝ᵥ x)^4) ≤ fourthC := by
  let g := fun u (x : V n) => Real.exp (u ⬝ᵥ x)
  have hg (u) : Continuous (g u) := by unfold g dotProduct; fun_prop
  have h (u : V n) (he : energy u = 1) : avg (g u) ≤ Real.exp (1/2) := by
    have hm := (Linear.mgf_bounds u).2
    rw [show Linear.dot u u = 1 by simpa only [energy,sq,Linear.dot] using he] at hm
    exact hm
  have hv := h v hu
  have hw := h (-v) (by simpa [energy] using hu)
  have hi : Continuous (fun x => 24 * (g v x + g (-v) x)) := by fun_prop
  refine (avg_mono (good_cont (by unfold dotProduct; fun_prop)) (good_cont hi) ?_).trans ?_
  · intro x _
    have ht := Real.pow_div_factorial_le_exp _ (abs_nonneg (v ⬝ᵥ x)) 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (v ⬝ᵥ x)^4)] at ht
    norm_num [Nat.factorial] at ht
    have hp : Real.exp |v ⬝ᵥ x| ≤ g v x + g (-v) x := by
      simp only [g, neg_dotProduct]
      rcases le_total 0 (v ⬝ᵥ x) with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    linarith
  rw [avg_mul,avg_add (good_cont (hg _)) (good_cont (hg _))]
  unfold fourthC
  linarith

theorem energy_eq (v : V n) : energy v = v ⬝ᵥ v := by simp only [energy,dotProduct,sq]

theorem pull_second (A : Frame n) (v : V n) :
    (∫ x, (v ⬝ᵥ x)^2 * reference A x) = energy (v ᵥ* mat A) / 3 := by
  rw [avg_act A (fun x => (v ⬝ᵥ x)^2)]
  have he (x) : v ⬝ᵥ A x = (v ᵥ* mat A) ⬝ᵥ x := by
    rw [← mat_act, dotProduct_mulVec]
  simp_rw [he]
  exact Match.cube_second _

/-- Small TV forces a lower bound for the covariance in every direction.
Only the fourth moment on the original cube is used. -/
theorem unit_lower (A : Frame n) {δ : ℝ} (hd : 0 < δ)
    (v : V n) (hu : energy v = 1) :
    1/3 ≤ energy (v ᵥ* mat A) / 3 + δ*fourthC +
      δ⁻¹ * (2 * tv (cube n) (reference A)) := by
  let F := fun x => (v ⬝ᵥ x)^2
  let G := fun x => (v ⬝ᵥ x)^4
  have hf : Continuous F := by unfold F dotProduct; fun_prop
  have hg : Continuous G := by unfold G dotProduct; fun_prop
  have hi := int_ref A hf
  have hj := Integrable.const_mul (good_cont hg) δ
  have hk : Integrable (fun x => δ⁻¹ * |cube n x - reference A x|) :=
    ((cube_isLaw n).integrable.sub (reference_isLaw A).integrable).abs.const_mul δ⁻¹
  have hp (x : V n) : F x * cube n x ≤
      (F x * reference A x + δ * (G x * cube n x)) +
        δ⁻¹ * |cube n x - reference A x| := by
    have h1 := (cube_isLaw n).nonneg x
    have h2 := (reference_isLaw A).nonneg x
    have h3 : 0 ≤ F x := sq_nonneg _
    have h4 : 0 ≤ G x := by unfold G; positivity
    rcases le_total (F x) δ⁻¹ with h|h
    · have hl := mul_le_mul_of_nonneg_right h (abs_nonneg (cube n x-reference A x))
      have hm := mul_le_mul_of_nonneg_left (le_abs_self (cube n x-reference A x)) h3
      linarith only [hl,hm,show 0 ≤ δ*(G x*cube n x) by positivity]
    have hm : F x ≤ δ * G x := by
      have hl := (inv_le_iff_one_le_mul₀ hd).mp h
      rw [show G x = (F x)^2 by unfold F G; ring]
      nlinarith only [mul_le_mul_of_nonneg_right hl h3]
    linarith only [mul_le_mul_of_nonneg_right hm h1,mul_nonneg h3 h2,
      show 0 ≤ δ⁻¹ * |cube n x-reference A x| by positivity]
  have he : (∫ x, F x * cube n x) = 1/3 :=
    (Match.cube_second v).trans (by rw [show (∑ i, v i^2) = 1 from hu])
  have hij : Integrable (fun x => F x * reference A x + δ * (G x * cube n x)) := hi.add hj
  have hh := integral_mono (μ := volume) (good_cont hf) (hij.add hk) hp
  simp only [Pi.add_apply] at hh
  rw [he,integral_add hij hk,integral_add hi hj,integral_const_mul,
    integral_const_mul] at hh
  rw [← pull_second,tv,mul_div_cancel₀ _ two_ne_zero]
  exact hh.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fourth v hu) hd.le)) le_rfl)

theorem energy_smul (a : ℝ) (v : V n) : energy (a • v) = a^2 * energy v := by
  simp [energy,mul_pow,Finset.mul_sum]

def threshold (η : ℝ) := η * (η / (12 * fourthC)) / 24

theorem threshold_pos {η : ℝ} (hη : 0 < η) : 0 < threshold η := by
  have := fourth_pos
  unfold threshold
  positivity

variable {A : Frame n} {η : ℝ}

theorem bi_lower (hη : 0 < η) (ht : tv (cube n) (reference A) ≤ threshold η)
    (v : V n) : (1-η/2)*energy v ≤ energy (v ᵥ* mat A) := by
  let δ := η / (12 * fourthC)
  have hc := fourth_pos
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : δ*fourthC = η/12 := by unfold δ; field_simp
  have h2 : δ⁻¹ * (2 * tv (cube n) (reference A)) ≤ η/12 := by
    rw [inv_mul_le_iff₀ hd]
    change _ ≤ η*δ/24 at ht
    linarith only [ht]
  rcases (energy_nn v).eq_or_lt with h|h
  · rw [← h,mul_zero]; exact energy_nn _
  let u := (Real.sqrt (energy v))⁻¹ • v
  have hu : energy u = 1 := by
    rw [energy_smul,inv_pow,energy_sq,inv_mul_cancel₀ h.ne']
  have h3 : 1-η/2 ≤ energy (u ᵥ* mat A) := by
    linarith only [unit_lower A hd u hu,h1,h2]
  unfold u at h3
  rw [smul_vecMul,energy_smul,inv_pow,energy_sq,le_inv_mul_iff₀ h,mul_comm] at h3
  exact h3

theorem bi_upper (hη : 0 < η) (h1 : η ≤ 1) (ht : tv (cube n) (reference A) ≤ threshold η)
    (v : V n) : energy (v ᵥ* mat A) ≤ (1+η)*energy v := by
  have hs := bi_lower hη ((tv_inverse A).le.trans ht) (v ᵥ* mat A)
  rw [vecMul_vecMul,mat_right,vecMul_one] at hs
  have hm : 1 ≤ (1+η)*(1-η/2) := by nlinarith
  refine (le_mul_of_one_le_left (energy_nn _) hm).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem row_unit (hη : 0 < η) (h1 : η ≤ 1) (ht : tv (cube n) (reference A) ≤ threshold η)
    (i : Fin n) : |mat A i ⬝ᵥ mat A i - 1| ≤ η := by
  let e : V n := Pi.single i 1
  have he : energy e = 1 := by simp [energy,e,Pi.single_apply]
  have hv : e ᵥ* mat A = mat A i := by
    ext j
    simp [vecMul,dotProduct,e,Pi.single_apply]
  have h := bi_lower hη ht e
  have hu := bi_upper hη h1 ht e
  rw [hv,he,energy_eq] at h hu
  rw [abs_le];constructor <;> linarith

theorem col_unit (hη : 0 < η) (h1 : η ≤ 1) (ht : tv (cube n) (reference A) ≤ threshold η)
    (j : Fin n) : energy ((mat A)ᵀ j) ≤ 1+η := by
  let v : V n := (mat A)ᵀ j
  have he : (v ᵥ* mat A) j = energy v := (energy_eq v).symm
  have h := Finset.single_le_sum (f := fun i => ((v ᵥ* mat A) i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [he] at h
  have hh := h.trans (bi_upper hη h1 ht v)
  change energy v ≤ _
  rcases (energy_nn v).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  rw [sq] at hh
  exact le_of_mul_le_mul_right hh hz

end Local
end Diagonal.Transition.Crossing
