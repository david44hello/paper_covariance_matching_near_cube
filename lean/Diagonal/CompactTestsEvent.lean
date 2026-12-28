-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsBump
public import Diagonal.LinearTests
public import Diagonal.EscapeMoments
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {n : ℕ} {f : Density (n+1)} {h : ℝ → ℝ} {H C : ℝ}

def window (i : Fin (n+1)) (I : Set ℝ) := {x : V (n+1) | x i ∈ I}

def marginalTest (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) (j : Fin n) (t : ℝ) :=
  ∫ y, h (y j) * sectionAt f i t y

theorem window_mass (hf : IsLaw f) (i : Fin (n+1)) {I : Set ℝ} (hI : MeasurableSet I) :
    (∫ x in window i I, f x) = ∫ t in I, marginal f i t := by
  have hw : MeasurableSet (window i I) := hI.preimage (measurable_pi_apply i)
  rw [← integral_indicator hw, integrate_split (hf.integrable.indicator hw) i,
    ← integral_indicator hI]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ I <;> simp [marginal,sectionAt,window,indicator,ht]

theorem window_test (t : Test h H) (hf : IsLaw f) (ho : OnCube f)
    (i : Fin (n+1)) (j : Fin n) {I : Set ℝ} (hI : MeasurableSet I) :
    (∫ x in window i I, h (x (i.succAbove j)) * f x) =
      ∫ y in I, marginalTest f h i j y := by
  have hw : MeasurableSet (window i I) := hI.preimage (measurable_pi_apply i)
  have hi := test_int hf ho t.toBoundedTest (i.succAbove j)
  rw [← integral_indicator hw,integrate_split (hi.indicator hw) i,← integral_indicator hI]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ I <;> simp [marginalTest,sectionAt,window,indicator,hs]

theorem test_integrable (t : Test h H) (hf : IsLaw f) (ho : OnCube f)
    (i : Fin (n+1)) (j : Fin n) : Integrable (marginalTest f h i j) := by
  have hi := test_int hf ho t.toBoundedTest (i.succAbove j)
  have he := ((split_integrable_iff _ i).mpr hi).integral_prod_left
  unfold marginalTest
  simpa only [sectionAt,Fin.insertNth_apply_succAbove] using he

def projectionTest (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) (v : V n) (x : V (n+1)) :=
  ∑ j, v j * (h (x (i.succAbove j)) - Affinity.average f h (i.succAbove j))

/-- The §4 operator estimate for the Lipschitz test, before conditioning. -/
def Variance (f : Density (n+1)) (h : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ i (v : V n), (∫ x, projectionTest f h i v x ^ 2 * f x) ≤ C * ∑ j, v j ^ 2

def tailMean (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) (S : Set (V (n+1))) (j : Fin n) :=
  ∫ x in S, (h (x (i.succAbove j)) - Affinity.average f h (i.succAbove j)) * f x

theorem tail_bound (t : Test h H) (hf : IsLaw f) (ho : OnCube f) (hv : Variance f h C)
    (hC : 0 < C) (i : Fin (n+1)) (S : Set (V (n+1))) :
    (∑ j, tailMean f h i S j ^ 2) ≤ C * ∫ x in S, f x := by
  let v := tailMean f h i S
  have hcont : Continuous (projectionTest f h i v) := by
    have hc := t.cont
    unfold projectionTest
    fun_prop
  have he : (∫ x in S, projectionTest f h i v x * f x) = ∑ j, v j ^ 2 := by
    simp only [projectionTest,Finset.sum_mul,mul_assoc]
    have hi (j : Fin n) : IntegrableOn (fun x => v j *
        ((h (x (i.succAbove j)) - Affinity.average f h (i.succAbove j)) * f x)) S :=
      ((Linear.continuous_int ((t.cont.comp (continuous_apply _)).sub continuous_const)
        hf.integrable ho).const_mul _).integrableOn
    rw [integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,sq]; rfl
  have hi := Linear.continuous_int hcont hf.integrable ho
  have hj := Linear.continuous_int (g := fun x => projectionTest f h i v x ^ 2)
    (hcont.pow 2) hf.integrable ho
  have h1 := Escape.weighted_sq (hf.integrable.integrableOn (s := S)) hf.nonneg
    hi.integrableOn hj.integrableOn
  rw [he] at h1
  have h2 := (setIntegral_le_integral (s := S) hj
    (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x)))).trans (hv i v)
  have h3 : 0 ≤ ∫ x in S, f x := integral_nonneg hf.nonneg
  rcases (show 0 ≤ ∑ j, v j ^ 2 by positivity).eq_or_lt with hz|hz
  · exact hz.ge.trans (mul_nonneg hC.le h3)
  apply le_of_mul_le_mul_right _ hz
  change (∑ j, v j ^ 2) * _ ≤ _
  unfold v at *
  linarith only [h1,mul_le_mul_of_nonneg_left h2 h3]

theorem event_CS {g : ℝ → ℝ} {S : Set ℝ} (hs : S ⊆ Icc (-1) 1)
    (hi : IntegrableOn g S) (hj : IntegrableOn (fun x => g x ^ 2) S) :
    (∫ x in S, g x)^2 ≤ 2 * ∫ x in S, g x ^ 2 := by
  let m := ∫ x in S, g x
  have hc : IntegrableOn (fun _ => m^2) S :=
    (continuous_const.continuousOn.integrableOn_Icc).mono_set hs
  have he := integral_mono (Integrable.const_mul hi (4*m)) (hc.add (Integrable.const_mul hj 4))
    (show (fun x => 4*m * g x) ≤ (fun x => m^2 + 4 * g x^2) from fun x => by
      linarith only [sq_nonneg (m-2*g x)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add hc (Integrable.const_mul hj _), integral_const_mul,
    setIntegral_const,smul_eq_mul] at he
  have hb : volume.real S ≤ 2 := (measureReal_mono hs
    (isCompact_Icc.measure_lt_top.ne)).trans (by norm_num [Real.volume_real_Icc])
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg m)
  unfold m at he hh
  linarith only [he,hh]

end Diagonal.CompactTests

