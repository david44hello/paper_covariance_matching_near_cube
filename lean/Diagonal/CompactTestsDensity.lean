-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsSlice
public import Diagonal.CompactTestsBridge
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

namespace FromPaths

variable {n : ℕ} {f : Density (n+2)} {i : Fin (n+2)} {j : Fin (n+1)}
    {F : ℝ → ℝ → ℝ} {B ρ : ℝ}

def pair (f : Density (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) (x : ℝ) :=
  marginal (sectionAt f i x) j

theorem fact {t : ℝ} (ht : 0 < marginal f i t) (y : ℝ) :
    marginal f i t * marginal (cond f i t) j y = pair f i j t y := by
  rw [Affinity.cond,ite_eq_right ht.ne']
  simp only [pair, marginal, sectionAt]
  rw [integral_div]
  exact mul_div_cancel₀ _ ht.ne'

theorem pair_chord (hf : IsLaw f) (ho : OnCube f) {t u x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : 0 < pair f i j t x) (hy : 0 < pair f i j u y) :
    0 < pair f i j (a*t+b*u) (a*x+b*y) ∧
    a * Real.log (pair f i j t x) + b * Real.log (pair f i j u y) ≤
      Real.log (pair f i j (a*t+b*u) (a*x+b*y)) := by
  have h := OneDim.Projection.box_of_law hf ho
  exact OneDim.Projection.chord_marginal (OneDim.Projection.pl_box n)
    (h.slice i t) (h.slice i u) (h.slice i _) ha hb hab
    ((h.chord ha hb hab).sectionAt i t u) j x y hx hy

theorem int_mid_eq (g : ℝ → ℝ) : (∫ s, mid s * g s) = ∫ s in middle, g s := by
  rw [← integral_indicator (show MeasurableSet middle from measurableSet_Icc)]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    by_cases hx : |s| ≤ 1/2 <;> simp [mid,middle,lineBox,indicator,← abs_le])

theorem row_eq (hf : IsLaw f) (ho : OnCube f) {v : ℝ → ℝ} (hv : Continuous v) (x : ℝ)
    (h : ∀ y ∈ middle, pair f i j x y = density F x y) :
    (∫ z, mid (z j) * (v (z j) * sectionAt f i x z)) = row F v x := by
  have hi := mid_int (Diagonal.Paths.section_int hf ho i x
    (W := fun z => v (z j)) (hv.comp (continuous_apply j))) j
  rw [integrate_split hi j]
  have he (t : ℝ) :
      (∫ z, sectionAt (fun y : V (n+1) => mid (y j) * (v (y j) * sectionAt f i x y)) j t z) =
      mid t * (v t * pair f i j x t) := by
    simp only [pair,marginal,sectionAt,Fin.insertNth_apply_same, integral_const_mul]
  simp_rw [he]
  rw [int_mid_eq (fun t => v t * pair f i j x t)]
  exact setIntegral_congr_fun measurableSet_Icc (fun y hy => by rw [h y hy])

theorem restrict_pair (hf : IsLaw f) (ho : OnCube f)
    (h : ∀ x ∈ middle, ∀ y ∈ middle, pair f i j x y = density F x y)
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    (∫ x, (mid (x i) * u (x i)) * (mid (x (i.succAbove j)) * v (x (i.succAbove j))) * f x) =
    pairMoment F u v := by
  let G : Density (n+2) := fun x => mid (x i) *
    (mid (x (i.succAbove j)) * (u (x i) * v (x (i.succAbove j)) * f x))
  have hg : Integrable G := mid_int (mid_int (Linear.continuous_int
    ((hu.comp (continuous_apply _)).mul (hv.comp (continuous_apply _))) hf.integrable ho) _) _
  have he (t : ℝ) : (∫ y, sectionAt G i t y) = mid t * (u t *
      ∫ y, mid (y j) * (v (y j) * sectionAt f i t y)) := by
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sectionAt,G,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    ring
  refine Eq.trans (b := ∫ x, G x) (integral_congr_ae
    (Eventually.of_forall fun x => by unfold G; ring)) ?_
  rw [integrate_split hg i]
  simp_rw [he]
  rw [int_mid_eq (fun t => u t * ∫ y, mid (y j) * (v (y j) * sectionAt f i t y))]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [row_eq hf ho hv t (h t ht)]

/-- Concrete flatness inequalities from Lemma 2.2. F is a continuous
extension of minus the log relative pair density on the outer square. -/
structure FlatBox (f : Density (n+2)) (i : Fin (n+2)) (j : Fin (n+1))
    (F : ℝ → ℝ → ℝ) : Prop where
  cont : Joint F
  box : ∀ x ∈ outer, ∀ y ∈ outer, pair f i j x y = density F x y ∧ |F x y| ≤ 1
  pos : ∀ t, |t| ≤ 3/4 → 0 < marginal f i t
  upper : ∀ t, |t| ≤ 3/4 → ∀ y, pair f i j t y ≤ marginal f i t * (33/64)
  lower : ∀ t, |t| ≤ 3/4 → ∀ y, |y| ≤ 13/16 → marginal f i t * (1/4) ≤ pair f i j t y

theorem FlatBox.patch (h : FlatBox f i j F) (hf : IsLaw f) (ho : OnCube f) : Patch F := by
  refine ⟨h.cont, fun x hx y hy => (h.box x hx y hy).2,?_⟩
  intro x hx y hy t ht u hu a b ha hb hab
  have h1 := (h.box x hx y hy).1
  have h2 := (h.box t ht u hu).1
  have hc : Convex ℝ outer := convex_Icc _ _
  have h3 := (h.box _ (hc hx ht ha hb hab) _ (hc hy hu ha hb hab)).1
  simp only [smul_eq_mul] at h3
  have hl := (pair_chord hf ho ha hb hab
    (show 0 < pair f i j x y by rw [h1]; unfold density; positivity)
    (show 0 < pair f i j t u by rw [h2]; unfold density; positivity)).2
  rw [h1,h2,h3,density_log,density_log,density_log] at hl
  linarith only [hl,congrArg (fun z => z*Real.log 4) hab]

end FromPaths
end Diagonal.CompactTests

