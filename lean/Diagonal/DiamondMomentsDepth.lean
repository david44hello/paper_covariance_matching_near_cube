-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiamondMomentsBase
public import Diagonal.StripLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.StripProof
open PeakProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

namespace DiamondMoments

/-- At fixed free coordinates the original density is log-concave
along the average coordinate. -/
lemma chord (hf : IsLaw f) (w : ℝ) (z : V n) {x y u : ℝ} (hx : x ≤ u) (hy : u ≤ y) :
    min (f (fiber i k s w (x,z))) (f (fiber i k s w (y,z))) ≤ f (fiber i k s w (u,z)) := by
  let L := fun v => fiber i k s w (v,z)
  have hc (v t a b : ℝ) (hab : a+b=1) :
      L (a • v + b • t) = a • L v + b • L t := by
    unfold L
    rw [← fiber_combo i k s w (v,z) (t,z) a b hab]
    simp [Prod.smul_mk, ← add_smul, hab]
  apply chord_min (q := fun v => f (L v)) (fun _ => hf.nonneg _) _ hx hy
  constructor
  · intro v hv t ht a b ha hb hab
    change 0 < f (L (a • v + b • t))
    rw [hc v t a b hab]
    exact hf.concave.1 hv ht ha hb hab
  · intro v hv t ht a b ha hb hab
    dsimp only
    rw [hc v t a b hab]
    exact hf.concave.2 hv ht ha hb hab

/-- Projecting the chord inequality with the common density ceiling
preserves the additive bound on deficiencies. -/
lemma chord_missing (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    (w : ℝ) {x y u : ℝ} (hx : x ≤ u) (hy : u ≤ y) :
    let q := sectionQ i k s f p
    1-q u w ≤ (1-q x w) + (1-q y w) := by
  let g := fun t z => f (fiber i k s w (t,z))
  let C := (Q n).indicator (fun _ => ((2:ℝ)^(n+2))⁻¹ / p)
  have hg (t : ℝ) : Integrable (g t) := fill_integrable i k s hf ho hp hk ![t,w]
  have hC : Integrable C := (integrable_indicator_iff (box_compact n).measurableSet).mpr
    (integrableOn_const (box_compact n).measure_lt_top.ne)
  have ht (t : ℝ) (z : V n) : g t z ≤ C z := fill_domination i k s hf ho hp hk ![t,w] z
  have hb (z : V n) : g x z + g y z ≤ g u z + C z := by
    have h : min (g x z) (g y z) ≤ g u z := chord i k s hf w z hx hy
    rcases min_le_iff.mp h with h|h
    · exact add_le_add h (ht y z)
    · rw [add_comm (g x z)]
      exact add_le_add h (ht x z)
  have hxy : Integrable (fun z => g x z + g y z) := (hg x).add (hg y)
  have hu : Integrable (fun z => g u z + C z) := (hg u).add hC
  have h := integral_mono hxy hu hb
  rw [integral_add (hg x) (hg y), integral_add (hg u) hC] at h
  have hc : 4*p * (∫ z, C z) = 1 := by
    unfold C
    rw [integral_indicator_const _ (box_compact n).measurableSet,
      smul_eq_mul, box_volume, pow_add]
    field_simp
    norm_num
  change 1-4*p * (∫ z, g u z) ≤ (1-4*p * (∫ z, g x z)) + (1-4*p * (∫ z, g y z))
  linarith only [hc,mul_le_mul_of_nonneg_left h (show 0 ≤ 4*p by positivity)]

/-- Average the two-endpoint bound first on the left and then on the right.
Both cap intervals have the same length. -/
lemma average_chord {g : ℝ → ℝ} {u a b : ℝ} (hab : b ≤ a) (hu : |u| ≤ b)
    (hi : ∀ x y, IntegrableOn g (Icc x y))
    (hc : ∀ x y, x ≤ u → u ≤ y → g u ≤ g x + g y) :
    (a-b) * g u ≤ (∫ x in Icc (-a) (-b), g x) + ∫ y in Icc b a, g y := by
  rcases hab.eq_or_lt with he|he
  · subst a
    simp
  have hconst (x y c : ℝ) : IntegrableOn (fun _ => c) (Icc x y) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hv {x y : ℝ} (h : x ≤ y) (c : ℝ) :
      (∫ _ : ℝ in Icc x y, c) = (y-x)*c := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le h]
  let L := ∫ x in Icc (-a) (-b), g x
  have hleft (y : ℝ) (hy : y ∈ Icc b a) :
      (a-b) * g u ≤ L + (a-b) * g y := by
    have h := setIntegral_mono_on (hconst (-a) (-b) (g u))
      (show IntegrableOn (fun x => g x + g y) (Icc (-a) (-b)) from
        (hi (-a) (-b)).add (hconst _ _ (g y))) measurableSet_Icc
      (fun x hx => hc x y (hx.2.trans (abs_le.mp hu).1) ((abs_le.mp hu).2.trans hy.1))
    rw [integral_add (hi _ _) (hconst _ _ _), hv (neg_le_neg hab), hv (neg_le_neg hab),
      show -b - -a = a-b by ring] at h
    exact h
  have h := setIntegral_mono_on (hconst b a ((a-b)*g u))
    (show IntegrableOn (fun y => L + (a-b)*g y) (Icc b a) from
      (hconst b a L).add ((hi b a).const_mul (a-b))) measurableSet_Icc hleft
  rw [integral_add (hconst _ _ _) ((hi b a).const_mul _), hv hab, hv hab,
    integral_const_mul, ← mul_add] at h
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr he)).mp h

lemma line (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    {u w : ℝ} (hu : |u| ≤ 1-radius p) (hw : |w| ≤ radius p) :
    (radius p - |w|) * (1 - sectionQ i k s f p u w) ≤
      capLine (sectionQ i k s f p) (radius p) w := by
  have hi := section_int (g := fun t => sectionQ i k s f p t w)
    ((sectionQ_measurable i k s hf p).comp (measurable_id.prodMk measurable_const))
    (fun t => sectionQ_nonneg i k s hf hp t w) (fun t => sectionQ_le_one i k s hf ho hp hk t w)
  rw [show radius p - |w| = 1 - |w| - (1 - radius p) by ring]
  exact average_chord (g := fun t => 1 - sectionQ i k s f p t w) (by linarith) hu
    (fun a b => (integrableOn_const isCompact_Icc.measure_lt_top.ne).sub (hi a b))
    (fun _ _ hx hy => chord_missing i k s hf ho hp hk w hx hy)

lemma depth_int (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p) (r u : ℝ) :
    IntegrableOn (fun w => (r-|w|)*(1-sectionQ i k s f p u w)) (core r) := by
  have hg : IntegrableOn (fun w => 1 - sectionQ i k s f p u w) (core r) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).sub
      (fiber_int i k s hf ho hp hk u).integrableOn
  exact IntegrableOn.continuousOn_mul (by fun_prop) hg isCompact_Icc

end DiamondMoments

/-- The weighted depth estimate in §9 follows directly from chords of f
before projection, without assuming a marginal concavity theorem. -/
theorem sectionQ_depth_integral (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p < 1)
    (hk : Peak f p) {u : ℝ} (hu : |u| ≤ 1-radius p) :
    let q := sectionQ i k s f p
    let r := radius p
    (∫ w in core r, (r-|w|)*(1-q u w)) ≤ capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  have hi : IntegrableOn (capLine q r) (core r) :=
    (sectionQ_distance i k s hf ho hp hp' hk).1
  have hm := DiamondMoments.depth_int i k s hf ho hp hk r u
  exact setIntegral_mono_on hm hi measurableSet_Icc fun _ hw =>
    DiamondMoments.line i k s hf ho hp hk hu (abs_le.mpr hw)

end Diagonal.StripProof
