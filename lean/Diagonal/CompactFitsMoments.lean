-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsBackground
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

/-- Deficit functional of the domination of the coupled midpoint. -/
def loss (P : Joint (Fin n)) (O : Law (Fin n)) (γ : ℝ) (F : Points n → ℝ) :=
  Real.exp γ * expect O F - expect P (fun z => F (Paths.Transport.mid z))

variable {P : Joint (Fin n)} {O : Law (Fin n)} {γ : ℝ}

theorem loss_nn (hP : MidTests P O γ) {F : Points n → ℝ} (hc : Continuous F)
    (hn : ∀ x, 0 ≤ F x) : 0 ≤ loss P O γ F :=
  sub_nonneg.mpr (hP F hc hn)

theorem loss_cauchy (hP : MidTests P O γ) {F : Points n → ℝ} (hc : Continuous F) :
    loss P O γ F ^ 2 ≤ (Real.exp γ - 1) * loss P O γ (fun x => F x^2) := by
  let L := loss P O γ F
  let D := Real.exp γ - 1
  have he : 0 ≤ D := by
    have h := hP (fun _ => 1) continuous_const (fun _ => zero_le_one)
    simpa [D,expect,sub_nonneg] using h
  have aux (t : ℝ) : 0 ≤ loss P O γ (fun x => F x^2) - 2*t*L + t^2*D := by
    have hh := loss_nn hP (F := fun x => (F x-t)^2) ((hc.sub continuous_const).pow 2)
      (fun _ => sq_nonneg _)
    have h1 {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
        [BorelSpace X] (Q : ProbabilityMeasure X) (G : X → ℝ) (hg : Continuous G) :
        expect Q (fun x => (G x-t)^2) =
          expect Q (fun x => G x^2) - 2*t*expect Q G + t^2 := by
      have h2 : (fun x => (G x-t)^2) = fun x => G x^2 - (2*t)*G x + t^2 := by
        ext x; ring
      rw [h2]
      unfold expect
      have h3 : Integrable (fun x => G x ^ 2) (Q : Measure X) := test_integrable Q (hg.pow 2)
      have h4 := (test_integrable Q hg).const_mul (2*t)
      rw [integral_add (h3.sub' h4) (integrable_const _), integral_sub h3 h4, integral_const_mul]
      simp
    have h2 := h1 P (fun z => F (Paths.Transport.mid z)) (hc.comp continuous_mid)
    unfold L D loss
    unfold loss at hh
    rw [h1 O F hc,h2] at hh
    linarith only [hh]
  change L^2 ≤ D * _
  rcases he.eq_or_lt with hz|hp
  · have hzero : L = 0 := by
      by_contra h
      have ha := aux ((loss P O γ (fun x => F x^2)+1)/(2*L))
      rw [← hz,mul_zero,add_zero] at ha
      field_simp at ha
      linarith
    rw [hzero,← hz]
    simp
  have ha := aux (L/D)
  field_simp at ha
  linarith

theorem loss_bound (hP : MidTests P O γ) {F : Points n → ℝ} (hc : Continuous F)
    (h0 : expect O F = 0)
    (h4 : expect O (fun x => F x^4) ≤ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hg : Real.exp γ - 1 ≤ δ^2) :
    expect P (fun z => F (Paths.Transport.mid z)) ^ 2 ≤
      (1+2*K)*δ*(Real.exp γ - 1) := by
  have hn : 0 ≤ Real.exp γ - 1 := by
    have h := hP (fun _ => 1) continuous_const (fun _ => zero_le_one)
    simpa [expect,sub_nonneg] using h
  have hl := loss_cauchy hP hc
  have hs : loss P O γ F = -expect P (fun z => F (Paths.Transport.mid z)) := by
    rw [loss,h0,mul_zero,zero_sub]
  rw [hs,neg_sq] at hl
  have haux := loss_cauchy hP (F := fun x => F x^2) (hc.pow 2)
  have hnn : 0 ≤ expect O (fun x => F x^4) := integral_nonneg (fun _ => by positivity)
  have hu : loss P O γ (fun x => (F x^2)^2) ≤ 2*K := by
    unfold loss
    rw [show (fun x => (F x^2)^2) = (fun x => F x^4) by ext x; ring]
    exact (sub_le_self _ (integral_nonneg (fun _ => by positivity))).trans
      (mul_le_mul (by nlinarith) h4 hnn (by norm_num))
  have h2 := haux.trans (mul_le_mul hg hu
    (loss_nn hP ((hc.pow 2).pow 2) (fun _ => sq_nonneg _)) (sq_nonneg _))
  have h3 : loss P O γ (fun x => F x^2) ≤ (1+2*K)*δ := by
    have hK := hnn.trans h4
    apply le_of_sq_le_sq _ (by positivity)
    exact h2.trans (by
      rw [mul_comm,mul_pow (1+2*K)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  rw [mul_comm _ (Real.exp γ-1)]
  exact hl.trans (mul_le_mul_of_nonneg_left h3 hn)

end Diagonal.CompactFits
