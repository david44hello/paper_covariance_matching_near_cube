-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsProjection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

open Transport

abbrev Points (n : ℕ) := Transport.Box (Fin n)

theorem square_expect {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (P : ProbabilityMeasure X) {F : X → ℝ} (h : Continuous F) :
    expect P F ^ 2 ≤ expect P (fun x => F x ^ 2) := by
  rw [← sub_nonneg,← expect_center_sq P h]
  exact integral_nonneg fun _ => sq_nonneg _

theorem affine_expect {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (P : ProbabilityMeasure X) {F : X → ℝ} (h : Continuous F)
    (a b : ℝ) : expect P (fun x => a*F x+b) = a*expect P F+b := by
  unfold expect
  rw [integral_add ((test_integrable P h).const_mul _) (integrable_const _),integral_const_mul]
  simp

theorem midpoint_cauchy {P : Joint (Fin n)} {O : Law (Fin n)} {γ R : ℝ}
    (hm : MidTests P O γ) (hR : 0 < R)
    {F : Points n → ℝ} (hF : Continuous F) (hc : expect O F = 0)
    (hv : expect O (fun x => F x ^ 2) ≤ R) :
    expect P (fun z => F (mid z)) ^ 2 ≤ (Real.exp γ - 1)*R := by
  let d := expect P (fun z => F (mid z))
  let G := fun x => d * F x + R
  have hg : Continuous G := (continuous_const.mul hF).add continuous_const
  have h1 : expect O (fun x => G x ^ 2) ≤ d^2*R + R^2 := by
    have he : (fun x => G x ^ 2) = fun x => d^2 * F x^2 + 2*d*R * F x + R^2 := by
      ext x; unfold G; ring
    have hi : Integrable (fun x => F x ^ 2) (O : Measure (Points n)) := test_integrable O (hF.pow 2)
    have hj := test_integrable O hF
    rw [he]
    unfold expect at *
    erw [integral_add ((hi.const_mul _).add (hj.const_mul _)) (integrable_const _),
      integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,integral_const_mul,hc]
    simp only [integral_const,probReal_univ,one_smul,mul_zero,add_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg d)) le_rfl
  have h2 : (d^2 + R)^2 ≤ Real.exp γ * (d^2*R + R^2) := by
    have he := hm (fun x => G x^2) (hg.pow 2) (fun _ => sq_nonneg _)
    have ht := (square_expect P (hg.comp continuous_mid)).trans
      (he.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg γ)))
    have hb : expect P (G ∘ mid) = d*d+R :=
      affine_expect P (hF.comp continuous_mid) _ _
    rw [hb,← sq] at ht
    exact ht
  change d^2 ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < d^2+R by positivity)
  linarith only [h2]

theorem coords_cont : Continuous (coords (ι := Fin n)) :=
  continuous_pi fun j => continuous_coordinate j

theorem L_bary (A : Law (Fin n)) (u : V n) :
    expect A (fun x => L u (coords x)) = L u (bary A) := by
  unfold expect L coords
  rw [integral_finsetSum _ (fun j _ => (test_integrable A (continuous_coordinate j)).const_mul _)]
  simp [integral_const_mul,bary,expect]

theorem L_sub (u v w : V n) : L u (v-w) = L u v - L u w := by
  simp [L, mul_sub, Finset.sum_sub_distrib]

theorem N_sub (u v : V n) : N (u-v) = N (v-u) := by simp [N,sub_sq]; congr 1; apply Finset.sum_congr rfl; intros; ring

theorem abs_L (u v : V n) : |L u v| ≤ N u * N v := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  simpa only [sq_abs,N] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |u i|) (fun i => |v i|)

theorem mul_mid {A B O : Law (Fin n)} {P : Joint (Fin n)}
    (h : Couples P A B) (u : V n) :
    expect P (fun z => L u (coords (mid z) - bary O)) =
      L u ((fun j => (bary A j+bary B j)/2) - bary O) := by
  let F := fun x : Points n => L u (coords x)
  have hc : Continuous F := (show Continuous (L u) by unfold L; fun_prop).comp coords_cont
  have he : (fun z : Points n × Points n => L u (coords (mid z) - bary O)) =
      fun z => (F z.1 + F z.2)/2 - L u (bary O) := by
    ext z
    rw [L_sub]
    congr 1
    simp only [L,coords,Transport.mid,coordinate,F,← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he,L_sub]
  have hi := test_integrable P (hc.comp continuous_fst)
  have hj := test_integrable P (hc.comp continuous_snd)
  have ha : expect P (fun z => F z.1) = L u (bary A) := (h F hc).1.trans (L_bary A _)
  have hb : expect P (fun z => F z.2) = L u (bary B) := (h F hc).2.trans (L_bary B _)
  unfold expect at *
  erw [integral_sub ((hi.add hj).div_const 2) (integrable_const _),integral_div, integral_add hi hj]
  simp only [Function.comp_apply,ha,hb,integral_const,probReal_univ,one_smul]
  congr 1
  simp only [L, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mid_mean {A B O : Law (Fin n)} {P : Joint (Fin n)} {γ R : ℝ}
    (hc : Couples P A B) (hm : MidTests P O γ) (hR : 0 < R) (ho : CovBound O R) :
    N ((fun j => (bary A j+bary B j)/2) - bary O)^2 ≤ (Real.exp γ - 1)*R := by
  obtain ⟨u,hu,he⟩ := direction ((fun j => (bary A j+bary B j)/2) - bary O)
  let F := fun x : Points n => L u (coords x - bary O)
  have hF : Continuous F := (show Continuous (L u) by unfold L; fun_prop).comp
    (coords_cont.sub continuous_const)
  have hz : expect O F = 0 := by
    simp only [F,L_sub,expect]
    have hh : Continuous (fun x : Points n => L u (coords x)) :=
      (show Continuous (L u) by unfold L; fun_prop).comp coords_cont
    rw [integral_sub (test_integrable O hh) (integrable_const _)]
    have h := L_bary O u
    unfold expect at h
    simp [h]
  have hv : expect O (fun x => F x ^ 2) ≤ R := by
    refine (ho u).trans (mul_le_of_le_one_right hR.le ?_)
    rw [← N_sq]
    exact pow_le_one₀ (Real.sqrt_nonneg _) hu
  rw [← he,← mul_mid hc u]
  exact midpoint_cauchy hm hR hF hz hv

theorem cost_test {A B : Law (Fin n)} {P : Joint (Fin n)}
    (hc : Couples P A B) {F : Points n → ℝ} (hF : Continuous F) {k : ℝ}
    (hl : ∀ x y, |F x - F y| ≤ k * N (coords x - coords y)) :
    (expect A F - expect B F)^2 ≤ k^2 * rawCost P := by
  let H := fun z : Points n × Points n => F z.1 - F z.2
  have hh : Continuous H := (hF.comp continuous_fst).sub (hF.comp continuous_snd)
  have he : expect P H = expect A F - expect B F := by
    rw [← (hc F hF).1,← (hc F hF).2]
    exact integral_sub (test_integrable P (hF.comp continuous_fst))
      (test_integrable P (hF.comp continuous_snd))
  rw [← he]
  refine (square_expect P hh).trans ?_
  unfold rawCost expect
  rw [← integral_const_mul]
  apply integral_mono (test_integrable P (hh.pow 2))
    ((test_integrable P (continuous_finsetSum _ fun j _ =>
      (continuous_displacement j).pow 2)).const_mul _)
  intro z
  have ha := pow_le_pow_left₀ (abs_nonneg _) (hl z.1 z.2) 2
  rw [sq_abs,mul_pow,N_sq] at ha
  exact ha

end Diagonal.Paths
