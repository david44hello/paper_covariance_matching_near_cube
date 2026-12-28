-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiamondMomentsBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.StripProof
open PeakProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

namespace DiamondMoments

/-- Shift the squared transverse coordinate by its value at the strip edge. -/
def shifted (q : ℝ → ℝ → ℝ) (r u : ℝ) := ∫ w, (w^2-r^2)*q u w

lemma across_int (hf : IsLaw f) (ho : OnCube f) (p : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun y : ℝ × ℝ => g y.2 * sectionQ i k s f p y.1 y.2)
      (volume.prod volume) := by
  have hi : Integrable (fun x => g (pairMap i (i.succAbove k) s x).2 * f x) := by
    apply box_moment hf ho
    unfold pairMap pairCoord
    cases s <;> simp [orient] <;> fun_prop
  exact (sectionQ_test i k p s (fun y => g y.2) hi).1

lemma shifted_int (hf : IsLaw f) (ho : OnCube f) (p r : ℝ) :
    Integrable (shifted (sectionQ i k s f p) r) :=
  (across_int i k s hf ho p (g := fun w => w^2-r^2) (by fun_prop)).integral_prod_left

lemma shifted_total (hf : IsLaw f) (ho : OnCube f) (p r : ℝ) :
    (∫ u, shifted (sectionQ i k s f p) r u) =
      2*p * (transverse f i (i.succAbove k) s + pairCoord i (i.succAbove k) s (mean f)^2)
        - r^2 * (2*p) := by
  let q := sectionQ i k s f p
  have hi := across_int i k s hf ho p (g := fun w => w^2) (by fun_prop)
  have hq := sectionQ_integrable i k s hf p
  have h₁ : Integrable (fun u => ∫ w, w^2*q u w) := hi.integral_prod_left
  have h₂ : Integrable (marginal q) := hq.integral_prod_left
  have he : ∀ᵐ u, shifted q r u = (∫ w, w^2*q u w) - r^2*marginal q u := by
    filter_upwards [hi.prod_right_ae, hq.prod_right_ae] with u hu hv
    change Integrable (fun w => w^2*q u w) at hu
    change Integrable (q u) at hv
    simp only [shifted, sub_mul, integral_sub hu (hv.const_mul (r^2)),
      integral_const_mul, marginal]
  have hs : (∫ u, ∫ w, w^2*q u w) =
      2*p * (transverse f i (i.succAbove k) s + pairCoord i (i.succAbove k) s (mean f)^2) := by
    simpa only [ite_true, transverse, q] using sectionQ_second i k hf ho p s s
  have hm : (∫ u, marginal q u) = 2*p := sectionQ_mass i k s hf p
  rw [integral_congr_ae he, integral_sub h₁ (h₂.const_mul (r^2)), integral_const_mul, hs, hm]

lemma shifted_gap_int (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) :
    let r := radius p
    Integrable (fun u => shifted (sectionQ i k s f p) r u - shifted (modelQ r) r u) := by
  dsimp only
  rw [← model_eq i k s hp hp']
  exact (shifted_int i k s hf ho p _).sub'
    (shifted_int i k s (strip_body hp hp' _ _ _).isLaw (model_onCube i k s p) p _)

/-- The constant shift cancels by mass equality. The residual square of
the transverse mean is kept here with its exact sign. -/
lemma gain_identity (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1) :
    let q := sectionQ i k s f p
    let r := radius p
    gain f p i (i.succAbove k) s + 2*p*pairCoord i (i.succAbove k) s (mean f)^2 =
      ∫ u, shifted q r u - shifted (modelQ r) r u := by
  dsimp only
  rw [← model_eq i k s hp hp', integral_sub (shifted_int i k s hf ho p _)
    (shifted_int i k s (strip_body hp hp' _ _ _).isLaw (model_onCube i k s p) p _),
    shifted_total i k s hf ho p, shifted_total i k s (strip_body hp hp' _ _ _).isLaw
      (model_onCube i k s p) p, model_center i k s hp hp', gain]
  have h0 : pairCoord i (i.succAbove k) s 0 = 0 := by cases s <;> simp [pairCoord, orient]
  rw [h0]
  ring

lemma shifted_fiber (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    (r u : ℝ) :
    Integrable (fun w => (w^2-r^2)*sectionQ i k s f p u w) := by
  have hi : IntegrableOn (fun w => (w^2-r^2)*sectionQ i k s f p u w) (core 1) :=
    IntegrableOn.continuousOn_mul (by fun_prop)
      (fiber_int i k s hf ho hp hk u).integrableOn isCompact_Icc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro w hw
  have hw' : 1 < |w| := lt_of_not_ge fun h => hw (abs_le.mp h)
  rw [sectionQ_support i k s ho p u w (by linarith [abs_nonneg u]), mul_zero]

lemma shifted_model_fiber (r u : ℝ) :
    Integrable (fun w => (w^2-r^2)*modelQ r u w) := by
  have hi : IntegrableOn (fun w => (w^2-r^2)*modelQ r u w) (core (min r (1-|u|))) :=
    IntegrableOn.continuousOn_mul (by fun_prop) (model_fiber_int r u).integrableOn isCompact_Icc
  exact hi.integrable_of_forall_notMem_eq_zero fun w hw => by
    rw [modelQ, indicator_of_notMem hw, mul_zero]

/-- On the caps all the mass is within the strip and the model dominates q. -/
lemma shifted_cap (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    {u : ℝ} (hu : u ∉ core (1-radius p)) :
    let q := sectionQ i k s f p
    let r := radius p
    shifted q r u - shifted (modelQ r) r u ≤ r^2 * gap q r u := by
  let q := sectionQ i k s f p
  let r := radius p
  have hq : Integrable (q u) := fiber_int i k s hf ho hp hk u
  have hm := model_fiber_int r u
  have hsq := shifted_fiber i k s hf ho hp hk r u
  have hsm := shifted_model_fiber r u
  change shifted q r u - shifted (modelQ r) r u ≤ r^2 * gap q r u
  unfold shifted gap marginal
  rw [← integral_sub hsq hsm, ← integral_sub hm hq, ← integral_const_mul]
  refine integral_mono (hsq.sub' hsm) ((hm.sub' hq).const_mul _) ?_
  intro w
  have h : q u w ≤ modelQ r u w := cap_compare i k s hf ho hp hk hu w
  dsimp only [q, r] at *
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg w)]

end DiamondMoments

/-- Integrability in the average coordinate of the exterior weighted moment. -/
theorem sectionQ_exterior_int (hf : IsLaw f) (ho : OnCube f) (p : ℝ) :
    let q := sectionQ i k s f p
    let r := radius p
    IntegrableOn (fun u => ∫ w in {w : ℝ | r < |w|}, (w^2-r^2)*q u w) (core (1-r)) := by
  let r := radius p
  have h := DiamondMoments.across_int i k s hf ho p (g := fun w => w^2-r^2) (by fun_prop)
  have hi : Integrable (fun y : ℝ × ℝ => (y.2^2-r^2) * sectionQ i k s f p y.1 y.2)
      ((volume.restrict (core (1-r))).prod (volume.restrict {w : ℝ | r < |w|})) := by
    rw [Measure.prod_restrict]
    exact h.integrableOn
  exact hi.integral_prod_left

end Diagonal.StripProof
