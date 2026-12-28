-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftConvergence
public import Diagonal.PathsLiftSquare
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

/-- For an upper covariance bound one may subtract any fixed origin.
This permits use of the barycenter of the limiting horizontal law. -/
theorem center_le {ι : Type} [Fintype ι] (A : Law ι) (v c : ι → ℝ) :
    expect A (fun x => (∑ j, v j*(coordinate j x - bary A j))^2) ≤
    expect A (fun x => (∑ j, v j*(coordinate j x - c j))^2) := by
  let F := fun x : Transport.Box ι => ∑ j, v j*(coordinate j x-c j)
  have hi (j) : Continuous (fun x : Transport.Box ι => v j * (coordinate j x-c j)) :=
    continuous_const.mul ((continuous_coordinate j).sub continuous_const)
  have hc : Continuous F := continuous_finsetSum _ (fun j _ => hi j)
  have h1 : expect A F = ∑ j, v j*(bary A j-c j) := by
    unfold F expect
    rw [integral_finsetSum _ (fun j _ => test_integrable A (hi j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul,integral_sub (test_integrable A (continuous_coordinate j))
      (integrable_const _)]
    simp [bary,expect]
  have h2 (x) : (∑ j, v j*(coordinate j x - bary A j)) = F x - expect A F := by
    rw [h1]
    unfold F
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h2]
  rw [expect_center_sq A hc]
  exact sub_le_self _ (sq_nonneg _)

variable (P : Potential f) (i : Fin (n+1)) {t R ε : ℝ}

/-- Integrate the vertical cubes first. Their first moments vanish and
the quadratic contribution is at most the vertical squared norm. -/
theorem body_square (ho : OnCube f) (hk : 0 < k) {A : Law (Fin n ⊕ Fin k)}
    (ha : UniformOn (body P i k t) A) (ht : 0 < mass P i k t)
    {F : V n → ℝ} (hF : Continuous F) (v : V k) :
    expect A (fun z => (F (left (coords z)) + L v (right (coords z))) ^ 2) ≤
      (P.M * (∫ x, F x^2 * sectionAt f i t x)) / mass P i k t + ∑ j, v j^2 := by
  let c := ∑ j, v j^2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : Continuous (fun z : Space n k => (F (left z)+L v (right z))^2) := by
    have h := hF.comp (cont_left (k:=k))
    exact (h.add (show Continuous (fun z : Space n k => L v (right z)) by
      unfold L right; fun_prop)).pow 2
  rw [eval_uniform P i ho hk ha hg]
  simp only [left_join,right_join,fiber_square P i hk t]
  let G (x : V n) := ((F x)^2 + (rad P i k t x)^2/3*c) * density P i k t x
  let U (x : V n) := P.M*((F x)^2 * sectionAt f i t x) + c*density P i k t x
  have he (x : V n) : (F x^2 + rad P i k t x ^ 2/3*c) * (2^k * density P i k t x) = 2^k * G x := by
    unfold G; ring
  have h1 : (∫ x, G x) ≤ ∫ x, U x := by
    have h0 (x) : 0 ≤ G x := by unfold G; exact mul_nonneg (by positivity) (density_nn _ _ _ _ _)
    have hj := section_int P.law ho i t (W := fun x => F x^2) (hF.pow 2)
    have hu : Integrable U := (hj.const_mul _).add ((box_density P i ho hk t).int.const_mul _)
    refine integral_mono_of_nonneg (Eventually.of_forall h0) hu (Eventually.of_forall fun x => ?_)
    have h2 : (rad P i k t x)^2/3 ≤ 1 := by
      linarith [pow_le_one₀ (rad_nn P i k t x) (rad_le P i k t x) (n:=2)]
    unfold G U
    linarith only [mul_le_mul_of_nonneg_left (density_le P i hk t x) (sq_nonneg (F x)),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hc (density_nn P i k t x))]
  change (∫ x, (F x^2 + rad P i k t x^2/3*c) * (2^k * density P i k t x)) /
    (2^k*mass P i k t) ≤ _ + c
  simp_rw [he]
  rw [integral_const_mul,mul_div_mul_left _ _ (by positivity : (2:ℝ)^k ≠ 0)]
  refine (div_le_div_of_nonneg_right h1 ht.le).trans ?_
  have hj := section_int P.law ho i t (W := fun x => F x^2) (hF.pow 2)
  unfold U
  rw [integral_add (hj.const_mul _) ((box_density P i ho hk t).int.const_mul _),
    integral_const_mul,integral_const_mul,add_div,show (∫ x, density P i k t x) = mass P i k t from rfl,
    mul_div_cancel_right₀ _ ht.ne']

theorem body_cov (ho : OnCube f) (hk : 0 < k) {A : Law (Fin n ⊕ Fin k)}
    (ha : UniformOn (body P i k t) A) (ht : 0 < mass P i k t)
    (he : P.M*marginal f i t ≤ (1+ε)*mass P i k t) (he0 : 0 < ε)
    {B : Law (Fin n)} (hb : Represents f i t B) (hR : 1 ≤ R) (hc : CovBound B R) :
    CovBound A ((1+ε)*R) := by
  intro u
  let v := left u
  let w := right u
  let a := R * ∑ j, v j^2
  let F (x : V n) := ∑ j, v j*(x j-bary B j)
  have hF : Continuous F := by unfold F; fun_prop
  have h1 : (∫ x, F x^2*sectionAt f i t x) ≤ a * marginal f i t := by
    rw [← div_le_iff₀ hb.1]
    have hx := hb.2 (fun y => F y^2) (hF.pow 2)
    simp only [Affinity.cond,ite_eq_right hb.1.ne',← mul_div_assoc,integral_div] at hx
    rw [← hx]
    exact hc v
  let c : Space n k := Sum.elim (bary B) (fun _ => 0)
  have heq (z : Transport.Box (Fin n ⊕ Fin k)) :
      (∑ j, u j*(coordinate j z - c j)) = F (left (coords z))+L w (right (coords z)) := by
    rw [Fintype.sum_sum_type]
    simp only [c,Sum.elim_inl,Sum.elim_inr,sub_zero]
    rfl
  refine (center_le A u c).trans ?_
  simp_rw [heq]
  refine (body_square P i ho hk ha ht hF w).trans ?_
  rw [Fintype.sum_sum_type,mul_add]
  apply add_le_add
  · have hR' : 0 < R := by linarith
    have h0 : 0 ≤ a := mul_nonneg hR'.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [div_le_iff₀ ht]
    change _ ≤ (1+ε)*R*(∑ j, v j^2)*mass P i k t
    have h2 := mul_le_mul_of_nonneg_left he h0
    unfold a at h1 h2
    linarith only [h2,mul_le_mul_of_nonneg_left h1 P.pos.le]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le (by linarith) hR)

end Diagonal.Paths.Lifting
