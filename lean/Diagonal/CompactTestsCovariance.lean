-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsEvent
public import Diagonal.CompactTestsRectangle
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {n : ℕ} {f : Density (n+1)} {h : ℝ → ℝ} {H C B κ ρ : ℝ}

def residual (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) (g : V n)
    (j : Fin n) (s : ℝ) := marginalTest f h i j s - g j * marginal f i s

/-- A core interval of probability at least 1/2. The residual is an
unnormalized conditional moment, so its bound needs only the upper marginal
density estimate on the core. -/
structure Core (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) where
  I : Set ℝ
  meas : MeasurableSet I
  mid_sub : middle ⊆ I
  sub : I ⊆ Icc (-1) 1
  large : 1/2 ≤ ∫ x in window i I, f x
  g : V n
  int : ∀ j, IntegrableOn (fun x => residual f h i g j x ^ 2) I

namespace Core
variable {i : Fin (n+1)} (P : Core f h i)

def cost (j : Fin n) := ∫ s in P.I, residual f h i P.g j s ^ 2
def mass := ∫ x in window i P.I, f x
def leak := ∫ x in (window i P.I)ᶜ, f x

theorem prob (hf : IsLaw f) : P.mass + P.leak = 1 :=
  (integral_add_compl (P.meas.preimage (measurable_pi_apply i)) hf.integrable).trans hf.mass

theorem identity (t : Test h H) (hf : IsLaw f) (ho : OnCube f) (j : Fin n) :
    P.mass * entry f h i (i.succAbove j) =
      P.mass * (∫ s in middle, residual f h i P.g j s) -
      Affinity.average f mid i * (∫ s in P.I, residual f h i P.g j s) -
      Affinity.average f mid i * tailMean f h i (window i P.I)ᶜ j := by
  have hi := test_int hf ho t.toBoundedTest (i.succAbove j)
  have hw : MeasurableSet (window i P.I) := P.meas.preimage (measurable_pi_apply i)
  have hs (s : Set ℝ) (hm : MeasurableSet s) :
      (∫ x in s, residual f h i P.g j x) =
      (∫ x in window i s, h (x (i.succAbove j)) * f x) - P.g j * ∫ x in window i s, f x := by
    unfold residual
    rw [integral_sub (test_integrable t hf ho i j).integrableOn
      ((marginal_integrable hf i).const_mul _).integrableOn,integral_const_mul,
      window_mass hf _ hm,window_test t hf ho _ _ hm]
  have he : MeasurableSet (window i middle) :=
    measurableSet_Icc.preimage (measurable_pi_apply i)
  have ha : (∫ x in window i middle, f x) = Affinity.average f mid i := by
    rw [← integral_indicator he, Affinity.average]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : |x i| ≤ 1/2 <;> simp [indicator,mid,window,middle,lineBox,← abs_le])
  have hk : (∫ x in window i middle, h (x (i.succAbove j)) * f x) =
      kh f h i (i.succAbove j) := by
    rw [← integral_indicator he,kh]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : |x i| ≤ 1/2 <;> simp [indicator,mid,window,middle,lineBox,← abs_le])
  have hsum : (∫ x in window i P.I, h (x (i.succAbove j)) * f x) +
      (∫ x in (window i P.I)ᶜ, h (x (i.succAbove j)) * f x) =
      Affinity.average f h (i.succAbove j) := integral_add_compl hw hi
  have ht : tailMean f h i (window i P.I)ᶜ j =
      (∫ x in (window i P.I)ᶜ, h (x (i.succAbove j)) * f x) -
      Affinity.average f h (i.succAbove j) * P.leak := by
    simp only [tailMean,sub_mul]
    rw [integral_sub hi.integrableOn (hf.integrable.const_mul _).integrableOn,integral_const_mul]
    rfl
  rw [hs middle measurableSet_Icc,hs P.I P.meas,ha,hk,ht,entry,
    show P.leak = 1-P.mass by linarith only [P.prob hf],
    show (∫ x in window i P.I, h (x (i.succAbove j)) * f x) = _ from
      eq_sub_of_add_eq hsum]
  unfold mass
  ring

theorem entry_sq (t : Test h H) (hf : IsLaw f) (ho : OnCube f) (j : Fin n) :
    entry f h i (i.succAbove j) ^ 2 ≤
      48 * P.cost j + 12 * tailMean f h i (window i P.I)ᶜ j ^ 2 := by
  have hr : Integrable (residual f h i P.g j) :=
    (test_integrable t hf ho _ _).sub ((marginal_integrable hf i).const_mul _)
  have h1 : (∫ s in middle, residual f h i P.g j s)^2 ≤ 2 * P.cost j := by
    refine (event_CS (P.mid_sub.trans P.sub) hr.integrableOn ((P.int j).mono_set P.mid_sub)).trans ?_
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (P.int j)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall P.mid_sub)) (by norm_num)
  have h2 : (∫ s in P.I, residual f h i P.g j s)^2 ≤ 2 * P.cost j :=
    event_CS P.sub hr.integrableOn (P.int j)
  have hp : 1/2 ≤ P.mass := P.large
  have hp' : P.mass ≤ 1 := by
    have h : 0 ≤ P.leak := integral_nonneg hf.nonneg
    linarith only [P.prob hf,h]
  have ha : Affinity.average f mid i ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (avg_mid hf i)
  have aux (x y z : ℝ) : (x-y-z)^2 ≤ 3 * (x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 1/2) hp 2) (sq_nonneg (entry f h i (i.succAbove j)))
  rw [← mul_pow,← mul_pow,P.identity t hf ho] at h3
  have he := h3.trans (aux _ _ _)
  simp only [mul_pow] at he
  have hu := pow_le_one₀ (show 0 ≤ P.mass by linarith) hp' (n := 2)
  linarith only [he,h1,h2,mul_le_of_le_one_left (sq_nonneg (∫ s in middle,
    residual f h i P.g j s)) hu,mul_le_of_le_one_left (sq_nonneg (∫ s in P.I,
    residual f h i P.g j s)) ha,mul_le_of_le_one_left
      (sq_nonneg (tailMean f h i (window i P.I)ᶜ j)) ha]

end Core

/-- The core variance, path approximation and exceptional mass bounds of §4. -/
def TestPaths (B ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      Variance f h C ∧ ∃ P : ∀ i, Core f h i,
        (∑ i, ∑ j, (P i).cost j) ≤ C * z B f ∧ (∑ i, (P i).leak) ≤ C * z B f

theorem covariances (t : Test h H) (hp : TestPaths B ρ h) : Covariances B ρ h := by
  obtain ⟨d,C,hd,hC,he⟩ := hp
  refine ⟨d,48*C + 12*C*C,hd,by positivity,?_⟩
  intro m f hf ho hpair hz
  obtain ⟨hv,P,h1,h2⟩ := he f hf ho hpair hz
  have h3 (i) : (∑ j, entry f h i (i.succAbove j) ^ 2) ≤
      48 * (∑ j, (P i).cost j) + (12*C) * (P i).leak := by
    refine (Finset.sum_le_sum fun j _ => (P i).entry_sq t hf ho j).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mul_assoc 12 C]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tail_bound t hf ho hv hC i (window i (P i).I)ᶜ) (by norm_num))
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hC.le]

end Diagonal.CompactTests

