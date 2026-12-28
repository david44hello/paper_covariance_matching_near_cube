-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MarginalsBase
public import Diagonal.EscapePoincare
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.PoincareApplication
open Escape
variable {n : ℕ} {f : Density n}

/-- Absorb any polynomial weight into half the exponential decay rate.
This works also in dimension zero. -/
theorem moments (hf : IsLaw f) (k : ℕ) : Integrable (fun x => ‖x‖ ^ k * f x) := by
  obtain ⟨C,b,hC,hb,he⟩ := Marginals.envelope hf
  let a := b / 2
  have ha : 0 < a := half_pos hb
  let M := (k.factorial : ℝ) / a ^ k
  refine ((Marginals.exp_int n ha).const_mul (M * C)).mono'
    ((continuous_norm.pow k).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  have h : ‖x‖ ^ k ≤ M * Real.exp (a * ‖x‖) := by
    have hp := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le (norm_nonneg x)) k
    rw [mul_pow,div_le_iff₀ (by positivity)] at hp
    unfold M
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hp.trans_eq (mul_comm _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) _) (hf.nonneg x))]
  refine (mul_le_mul h (he x) (hf.nonneg x) (by unfold M; positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,show a * ‖x‖ + -b * ‖x‖ = -a * ‖x‖ by unfold a; ring]

theorem form_bound (A : Mat n) (x : V n) :
    |form A x| ≤ (∑ i, ∑ j, |A i j|) * ‖x‖ ^ 2 := by
  have h (i : Fin n) : |x i| ≤ ‖x‖ := by simpa using norm_le_pi_norm x i
  unfold form
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul,abs_mul,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h i) (h j) (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

/-- The square of the centered quadratic is integrable without a
coordinate variance normalization or a bound on the covariance. -/
theorem shift_square (hf : IsLaw f) (A : Mat n) :
    Integrable (fun x => shift A f x ^ 2 * f x) := by
  let B := ∑ i, ∑ j, |A i j|
  have hc : Continuous (fun x => shift A f x ^ 2) := by unfold shift form; fun_prop
  refine (((moments hf 4).const_mul (18 * B ^ 2)).add
    (hf.integrable.const_mul (18 * avg A f ^ 2))).mono'
    (hc.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) (.of_forall fun x => ?_)
  have he : form A x ^ 2 ≤ B ^ 2 * ‖x‖ ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (form_bound A x) 2
    rwa [sq_abs,mul_pow,← pow_mul] at h
  have h : shift A f x ^ 2 ≤ 18 * B ^ 2 * ‖x‖ ^ 4 + 18 * avg A f ^ 2 := by
    unfold shift
    linarith only [he,sq_nonneg (form A x + avg A f)]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg _))]
  simpa only [Pi.add_apply,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right h (hf.nonneg x)

theorem mixed (hf : IsLaw f) (i j : Fin n) :
    Integrable (fun x => x i * x j * f x) :=
  LogConcaveEntropy278.Affine.integrable_coord_mul hf.asLogLaw.law hf.asLogLaw.moments i j

theorem projection_square (hf : IsLaw f) (v : V n) :
    Integrable (fun x => proj v x ^ 2 * f x) := by
  have he (x) : proj v x ^ 2 * f x =
      ∑ i, ∑ j, (v i * v j) * (x i * x j * f x) := by
    rw [sq,proj,Finset.sum_mul]
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (mixed hf i j).const_mul _

theorem shift_mean (hf : IsLaw f) (hc : Centered f) (A : Mat n) :
    Integrable (fun x => shift A f x * f x) ∧ (∫ x, shift A f x * f x) = 0 := by
  have hi (i j) : Integrable (fun x => A i j * (x i * x j * f x)) :=
    (mixed hf i j).const_mul _
  have he (x) : form A x * f x = ∑ i, ∑ j, A i j * (x i * x j * f x) := by
    simp only [form,Finset.sum_mul,mul_assoc]
  have hf' : Integrable (fun x => form A x * f x) := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have ha : (∫ x, form A x * f x) = avg A f := by
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    unfold avg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [cov,Matrix.of_apply,show mean f = 0 from hc,sub_zero,integral_const_mul]
  have h (x) : shift A f x * f x = 3 * (form A x * f x - avg A f * f x) := by
    unfold shift; ring
  simp_rw [h]
  refine ⟨(hf'.sub (hf.integrable.const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hf' (hf.integrable.const_mul _),
    integral_const_mul,ha,hf.mass]
  ring

end Diagonal.PoincareApplication
