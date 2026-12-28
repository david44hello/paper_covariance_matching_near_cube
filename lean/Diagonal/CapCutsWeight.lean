-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsProjection
public import Diagonal.QuadraticMGF

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open Match.QuadraticMGF (scoreAt score_cont score_mgf)
open scoped Matrix.Norms.Frobenius

/-- Density of the excess count, with each point of the union counted
once for free. It vanishes off the cube. -/
def excessCount (X : Cuts b M B) (n : ℕ) (x : V n) :=
  (∑ j, (X.cap n j).indicator (cube n) x) - (X.K n)ᶜ.indicator (cube n) x

def duplicate (X : Cuts b M B) (n : ℕ) : Sq n := (∑ j, X.omitted n j) - X.joint n

variable (X : Cuts b M B)

theorem excess_bounds (x : V n) :
    0 ≤ X.excessCount n x ∧ X.excessCount n x ≤ M.k * cube n x := by
  have hc := (cube_isLaw n).nonneg
  have hh (S : Set (V n)) : 0 ≤ S.indicator (cube n) x :=
    indicator_nonneg (fun y _ => hc y) x
  rw [excessCount]
  constructor
  · rw [sub_nonneg]
    by_cases hx : x ∈ Q n
    · by_cases hu : x ∈ (X.K n)ᶜ
      · obtain ⟨j,hj⟩ := (X.cap_union n x hx).mp hu
        have hle := Finset.single_le_sum
          (f:=fun j => (X.cap n j).indicator (cube n) x) (fun _ _ => hh _) (Finset.mem_univ j)
        rw [indicator_of_mem hj] at hle
        rw [indicator_of_mem hu]
        exact hle
      rw [indicator_of_notMem hu]
      exact Finset.sum_nonneg fun _ _ => hh _
    simp [indicator,cube_off_Q x hx]
  apply (sub_le_self _ (hh _)).trans
  calc
    _ ≤ ∑ _ : Fin M.k, cube n x := Finset.sum_le_sum fun j _ =>
      by by_cases hx : x ∈ X.cap n j
         · rw [indicator_of_mem hx]
         rw [indicator_of_notMem hx]; exact hc x
    _ = _ := by simp

theorem excess_integral {g : Density n} (hg : Continuous g) (hk : Body (X.K n)) :
    Integrable (fun x => X.excessCount n x * g x) ∧
    (∫ x, X.excessCount n x * g x) =
      (∑ j, ∫ x in X.cap n j, cube n x * g x) - ∫ x in (X.K n)ᶜ, cube n x * g x := by
  let F (x : V n) := cube n x * g x
  have hi : Integrable F := cube_test hg
  have hK := hk.1.measurableSet.compl
  have hj (j : Fin M.k) := hi.indicator (X.cap_meas n j)
  have hs : Integrable (fun x => ∑ j, (X.cap n j).indicator F x) :=
    integrable_finsetSum _ fun j _ => hj j
  have he (x : V n) : X.excessCount n x * g x =
      (∑ j, (X.cap n j).indicator F x) - (X.K n)ᶜ.indicator F x := by
    simp only [excessCount,sub_mul,Finset.sum_mul,F,Set.indicator_mul_left]
  simp_rw [he]
  refine ⟨hs.sub (hi.indicator hK),?_⟩
  rw [integral_sub hs (hi.indicator hK),integral_indicator hK,
    integral_finsetSum _ (fun j _ => hj j)]
  exact congrArg (fun z => z - ∫ x in (X.K n)ᶜ, F x)
    (Finset.sum_congr rfl fun i _ => integral_indicator (X.cap_meas n i))

theorem excess_mass (hb : 0 < b) :
    Tendsto (fun n => (∫ x, X.excessCount n x) / rate b n) atTop (𝓝 0) := by
  have h := (cube_ratio (X.tail_estimate hb)).const_sub 1
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [X.mass,X.bodies,rate_pos hb] with n hn hk hp
  have he := (X.excess_integral (g:=fun _ => 1) continuous_const hk.1).2
  simp only [mul_one,hn,← Finset.sum_mul,X.total,one_mul] at he
  rw [he,laws,tv_cut hk.1 (fun _ hx => hx.1),sub_div,div_self hp.ne']

theorem pairing_sum {m : ℕ} (A D : Sq n) (F : Fin m → Sq n) :
    pairing A ((∑ i, F i)-D) = (∑ i, pairing A (F i)) - pairing A D := by
  simp only [pairing,Matrix.sub_apply,Matrix.sum_apply,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm (f:=fun i j => ∑ k, A j k * F i j k)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem excess_pairing (A : Sq n) (hk : Body (X.K n)) :
    pairing A (X.duplicate n) =
      Real.sqrt n * ∫ x, X.excessCount n x * scoreAt A x := by
  rw [duplicate,pairing_sum,(X.excess_integral (score_cont A) hk).2,mul_sub,Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · exact pairing_removed (X.cap n j) A
  exact pairing_removed (X.K n)ᶜ A

theorem normalized_pairing (D : Sq n) (hd : D ≠ 0) :
    ∃ A : Sq n, Match.frob A = 1 ∧ pairing A D = ‖D‖ := by
  let t := ‖D‖⁻¹
  have hp := norm_pos_iff.mpr hd
  have he : ‖t • D‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t from inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  refine ⟨t • D,?_,?_⟩
  · rw [Match.frob,← frob_sq,he,one_pow,Real.sqrt_one]
  rw [pairing]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,← sq,← frob_sq]
  unfold t
  field_simp

end Diagonal.Envelope.Cuts
