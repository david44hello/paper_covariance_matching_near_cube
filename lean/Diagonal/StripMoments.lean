-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripSections
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1))
  {f : Density (n+2)} {p : ℝ}

def pairCoord (i j : Fin (n+2)) (s : Bool) (x : V (n+2)) : ℝ :=
  (x i + orient s (x j))/2

lemma fill_pair (s b : Bool) (y : V 2) (z : V n) :
    pairCoord i (i.succAbove k) b (fill i k s (y,z)) = y (if b = s then 1 else 0) := by
  cases s <;> cases b <;> simp [pairCoord, fill, orient] <;> ring

lemma pairCoord_mean (hf : IsLaw f) (ho : OnCube f) (s : Bool) :
    (∫ x, pairCoord i (i.succAbove k) s x * f x) =
      pairCoord i (i.succAbove k) s (mean f) := by
  have hi (j : Fin (n+2)) : Integrable (fun x => x j * f x) :=
    box_moment hf ho (continuous_apply j)
  cases s
  · simp only [pairCoord, orient, Bool.false_eq_true, ite_false, mean, ← sub_eq_add_neg]
    simp_rw [div_mul_eq_mul_div, sub_mul]
    rw [integral_div, integral_sub (hi _) (hi _)]
  · simp only [pairCoord, orient, ite_true, mean]
    simp_rw [div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add (hi _) (hi _)]

lemma pairVar_expand (hf : IsLaw f) (ho : OnCube f) (s : Bool) :
    pairVar f i (i.succAbove k) s =
      (∫ x, (pairCoord i (i.succAbove k) s x)^2 * f x) -
        (pairCoord i (i.succAbove k) s (mean f))^2 := by
  let U := pairCoord i (i.succAbove k) s
  have hu : Continuous U := by
    unfold U pairCoord
    cases s <;> simp [orient] <;> fun_prop
  have h₁ : Integrable (fun x => U x * f x) := box_moment hf ho hu
  have h₂ : Integrable (fun x => U x ^ 2 * f x) := box_moment hf ho (hu.pow 2)
  have h₃ := h₁.const_mul (2 * U (mean f))
  have h₄ := hf.integrable.const_mul (U (mean f) ^ 2)
  have he (x : V (n+2)) :
      (((x-mean f) i + orient s ((x-mean f) (i.succAbove k)))/2)^2 * f x =
      U x ^ 2 * f x - 2*U (mean f) * (U x * f x) + U (mean f)^2 * f x := by
    cases s <;> simp [U, pairCoord, orient] <;> ring
  unfold pairVar
  simp_rw [he]
  rw [integral_add (h₂.sub' h₃) h₄, integral_sub h₂ h₃, integral_const_mul,
    integral_const_mul, hf.mass]
  dsimp [U]
  rw [pairCoord_mean i k hf ho s]
  ring


def pairMap (i j : Fin (n+2)) (s : Bool) (x : V (n+2)) : ℝ × ℝ :=
  (pairCoord i j (!s) x, pairCoord i j s x)

lemma fill_pairMap (s : Bool) (y : V 2) (z : V n) :
    pairMap i (i.succAbove k) s (fill i k s (y,z)) = (y 0, y 1) := by
  cases s <;> simp [pairMap, fill_pair]

/-- Pushforward identity for any integrable weighted test, with the precise
normalization from §9. In particular this covers indicators of Borel sets. -/
theorem sectionQ_test (p : ℝ) (s : Bool) (g : ℝ × ℝ → ℝ)
    (hi : Integrable (fun x => g (pairMap i (i.succAbove k) s x) * f x)) :
    Integrable (fun y => g y * Function.uncurry (sectionQ i k s f p) y) ∧
    (∫ y, g y * Function.uncurry (sectionQ i k s f p) y) =
      2*p * ∫ x, g (pairMap i (i.succAbove k) s x) * f x := by
  let F := fun x => g (pairMap i (i.succAbove k) s x) * f x
  let e := (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm
  have hm : MeasurePreserving e := (volume_preserving_piFinTwo (fun _ => ℝ)).symm _
  have he : (fun y => g y * Function.uncurry (sectionQ i k s f p) y) =
      diamondQ i k s F p ∘ e := by
    ext y
    change g y * diamondQ i k s f p (e y) = diamondQ i k s F p (e y)
    simp only [diamondQ, F, fill_pairMap, integral_const_mul]
    change g y * _ = 4 * p * (g y * _)
    ring
  rw [he]
  refine ⟨hm.integrable_comp_of_integrable (diamondQ_int i k s hi p), ?_⟩
  exact (hm.integral_comp' _).trans (diamondQ_integral i k s hi p)

theorem projected_mass (hf : IsLaw f) (hp : 0 < p) (s : Bool) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) :
    (∫ x in pairMap i (i.succAbove k) s ⁻¹' E, f x) =
      ∫ y in E, Function.uncurry (sectionQ i k s f p) y / (2*p) := by
  have hm : Measurable (pairMap i (i.succAbove k) s) := by
    unfold pairMap pairCoord
    cases s <;> simp [orient] <;> fun_prop
  let g := E.indicator (fun _ => (1:ℝ))
  have he : (fun x => g (pairMap i (i.succAbove k) s x) * f x) =
      (pairMap i (i.succAbove k) s ⁻¹' E).indicator f := by
    ext x
    by_cases h : pairMap i (i.succAbove k) s x ∈ E <;> simp [g, h]
  have he' : (fun y => g y * Function.uncurry (sectionQ i k s f p) y) =
      E.indicator (Function.uncurry (sectionQ i k s f p)) := by
    ext y
    by_cases h : y ∈ E <;> simp [g, h]
  have h := (sectionQ_test i k (f := f) p s g (by
    rw [he]; exact hf.integrable.indicator (hE.preimage hm))).2
  rw [he, he', integral_indicator hE, integral_indicator (hE.preimage hm)] at h
  rw [integral_div, eq_div_iff (by positivity), mul_comm]
  exact h.symm


lemma sectionQ_axes (hf : IsLaw f) (ho : OnCube f) (p : ℝ) (s b : Bool)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u, ∫ w, g (if b = s then w else u) * sectionQ i k s f p u w) =
    2*p * ∫ x, g (pairCoord i (i.succAbove k) b x) * f x := by
  let G := fun y : ℝ × ℝ => g (if b = s then y.2 else y.1)
  have hi : Integrable (fun x => G (pairMap i (i.succAbove k) s x) * f x) := by
    apply box_moment hf ho
    unfold G pairMap pairCoord
    cases b <;> cases s <;> simp [orient] <;> fun_prop
  obtain ⟨hint,hm⟩ := sectionQ_test i k p s G hi
  rw [Measure.volume_eq_prod, integral_prod _ hint] at hm
  cases s <;> cases b <;> simpa [G, pairMap, Function.uncurry] using hm

theorem sectionQ_avg (hf : IsLaw f) (ho : OnCube f) (p : ℝ) (s : Bool) :
    (∫ u, u * ∫ w, sectionQ i k s f p u w) =
      2*p*((mean f i - (if s then mean f (i.succAbove k) else -mean f (i.succAbove k)))/2) := by
  have h := sectionQ_axes i k hf ho p s (!s) continuous_id
  simp only [id_eq] at h
  rw [pairCoord_mean i k hf ho] at h
  cases s <;> simpa [pairCoord, orient, sub_eq_add_neg, integral_const_mul] using h

theorem sectionQ_second (hf : IsLaw f) (ho : OnCube f) (p : ℝ) (s b : Bool) :
    (∫ u, ∫ w, (if b = s then w else u)^2 * sectionQ i k s f p u w) =
    2*p*((cov f i i + cov f (i.succAbove k) (i.succAbove k) +
      2*(if b then cov f i (i.succAbove k) else -cov f i (i.succAbove k)))/4 +
      pairCoord i (i.succAbove k) b (mean f)^2) := by
  rw [sectionQ_axes i k hf ho p s b (g := fun x => x^2) (by fun_prop),
    ← pairVar_cov hf ho, pairVar_expand i k hf ho]
  ring

/-- The strip deficiency as an integral of 1 - q over the part of the diamond
where |w| ≤ r, with neither an a.e. identification of sets nor suppressed
normalization factors. -/
theorem sectionQ_tv (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) (s : Bool) :
    2*p*tv f (uniform (strip p i (i.succAbove k) s)) =
      ∫ y in {y : ℝ × ℝ | |y.1|+|y.2| ≤ 1 ∧ |y.2| ≤ radius p},
        1 - sectionQ i k s f p y.1 y.2 := by
  let e := (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm
  have hm : MeasurePreserving e := (volume_preserving_piFinTwo (fun _ => ℝ)).symm _
  let D := {y : ℝ × ℝ | |y.1|+|y.2| ≤ 1 ∧ |y.2| ≤ radius p}
  have hd : MeasurableSet D := by
    change MeasurableSet ({y : ℝ × ℝ | |y.1|+|y.2| ≤ 1} ∩ {y | |y.2| ≤ radius p})
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  rw [diamondQ_tv i k s hf ho hp hp' hk, ← hm.integral_comp', ← integral_indicator hd]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change max ((diamondStrip p).indicator (fun _ => (1:ℝ)) (e y) - sectionQ i k s f p y.1 y.2) 0 =
    D.indicator (fun z => 1 - sectionQ i k s f p z.1 z.2) y
  by_cases h : y ∈ D
  · rw [indicator_of_mem (show e y ∈ diamondStrip p from h), indicator_of_mem h,
      max_eq_left (sub_nonneg.mpr (sectionQ_le_one i k s hf ho hp hk _ _))]
  · rw [indicator_of_notMem (show e y ∉ diamondStrip p from h), indicator_of_notMem h,
      max_eq_right (sub_nonpos.mpr (sectionQ_nonneg i k s hf hp _ _))]

end StripProof
end Diagonal
