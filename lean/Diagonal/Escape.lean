-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeAssembly
public import Diagonal.EscapeProjection
public import Diagonal.EscapePoincare
public import Diagonal.EscapeTilt
public import Diagonal.EscapeMGF
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! ## §10 and Theorem 1.5

`One` is a bounded log-concave marginal with two interior lower bounds.
`Two` records midpoint log-concavity, boundedness and the two Fubini identities.
`RawSections` gives Fubini and Prékopa for the tilted sections. The small
unconditional exponential moment is proved in `EscapeMGF`.
No estimate for a tail intersection, first exit, conditional mean, discarded
trace, matrix error, or entropy upper bound is taken as an input here.
-/

def Profiles (f : Density n) (B : ℝ) : Prop :=
  ∃ g : Fin n → ℝ → ℝ,
    (∀ i, Coord f i (g i) ∧ One (g i) (coordEscape f i) B) ∧
    (∀ i j, i ≠ j → ∃ r, Two f i j (g i) (g j) B r) ∧
    (Op f 1 → ∀ i, Sections f i (g i) B)

def ProfileInput : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧
      ∀ {n : ℕ} {f : Density n}, IsLaw f → Centered f → UnitVar f → Pair f ρ →
        escape f ≤ τ → Profiles f B



/-- Coordinate projection in dimension two with the usual Fubini identities.
Here r is the joint density. There is no density upper bound in the input. -/
structure PlaneMarginal (f : Density n) (i j : Fin n) (g h : ℝ → ℝ) (r : Density 2) : Prop where
  law : IsLaw r
  push : ∀ φ : Density 2, Measurable φ →
    (∫ z, φ (z ∘ ![i,j]) * f z) = ∫ u, φ u * r u
  row : ∀ x, Integrable (fun y => r ![x,y]) ∧ (∫ y, r ![x,y]) = g x
  col : ∀ y, Integrable (fun x => r ![x,y]) ∧ (∫ x, r ![x,y]) = h y
  rectangles : ∀ a b : Set ℝ, MeasurableSet a → MeasurableSet b →
    (∫ x in {x | x i ∈ a} ∩ {x | x j ∈ b}, f x) = ∫ t in a, ∫ u in b, r ![t,u]

theorem plane_to_two {ρ B : ℝ} (hc : Centered f) (hv : UnitVar f)
    (hp : Pair f ρ) (hr : 0 < ρ) (hr' : ρ < 1) (hb : 98304 / (1-ρ) ≤ B)
    {i j : Fin n} (hij : i ≠ j) {g h : ℝ → ℝ} {r : Density 2}
    (hpr : PlaneMarginal f i j g h r) :
    Two f i j g h B (fun x y => r ![x,y]) := by
  let e : Fin 2 → Fin n := ![i,j]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [e, hij, Ne.symm hij] at hab ⊢
  have hm : Centered r := by
    funext k
    have h1 : mean f (e k) = mean r k := hpr.push (fun u => u k) (measurable_pi_apply k)
    rw [show mean f = 0 from hc] at h1
    exact h1.symm
  have hcov (k l : Fin 2) : cov f (e k) (e l) = cov r k l := by
    simp only [cov, Matrix.of_apply, show mean f = 0 from hc, show mean r = 0 from hm, sub_zero]
    exact hpr.push (fun u => u k * u l) (by fun_prop)
  have hu : UnitVar r := fun k => (hcov k k).symm.trans (hv _)
  have hp' : Pair r ρ := by
    intro k l hkl
    rw [← hcov, ← hcov, ← hcov]
    exact hp _ _ (he.ne hkl)
  refine ⟨fun x y => hpr.law.nonneg _, fun x y =>
    (plane_bound hpr.law hm hu hr hr' hp' _).trans hb, ?_, hpr.row, hpr.col, hpr.rectangles⟩
  intro x y s v
  have hm' : (1/2 : ℝ) • (![x,y] + ![s,v] : V 2) = ![(x+s)/2, (y+v)/2] := by
    ext k
    fin_cases k <;> simp <;> ring
  have h1 := midpoint_lower hpr.law ![x,y] ![s,v]
  rw [hm'] at h1
  exact h1

/-- Ordinary one- and two-coordinate marginal facts. The parameter B sets
the inverse scale of a small linear tilt. The hypothesis applies without
an escape threshold or any density upper bounds. -/
def MarginalProfiles (f : Density n) (B : ℝ) : Prop :=
  ∃ g : Fin n → ℝ → ℝ,
    (∀ i, Coord f i (g i) ∧ UpperSemicontinuous (g i) ∧ (∀ t, 0 ≤ g i t) ∧
      ConcaveOn ℝ {t | 0 < g i t} (fun t => Real.log (g i t))) ∧
    (∀ i j, i ≠ j → ∃ r, PlaneMarginal f i j (g i) (g j) r) ∧
    (Op f 1 → Lines f ∧ ∀ i, RawSections f i (g i) B)

def MarginalInput : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ A : ℝ, ∀ B ≥ A, ∀ {n : ℕ} {f : Density n},
      IsLaw f → Centered f → UnitVar f → Pair f ρ → MarginalProfiles f B

theorem profile_input (hl : LinearInput) (hs : ScalarInput) (hm : MarginalInput) :
    ProfileInput := by
  obtain ⟨C, hC, hlin⟩ := hl ((1+(1:ℝ)/2)/2) (by norm_num) (by norm_num)
  intro ρ hr hr'
  obtain ⟨A, hA⟩ := hm ρ hr hr'
  let B := max (max A 1000) (max (32 * flatConst C + 1) (98304 / (1-ρ)))
  have hB0 : 1000 ≤ B := (le_max_right A 1000).trans (le_max_left _ _)
  have hB : 1 ≤ B := by linarith
  have hb : 0 < B := by linarith
  have hB' : 32 * flatConst C < B :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have htwoB : 98304 / (1-ρ) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min (1/17280) (1/B), B, by positivity, hB, ?_⟩
  intro n f hf hc hv hp he
  obtain ⟨g, hg, htwo, hsec⟩ := hA B ((le_max_left _ _).trans (le_max_left _ _)) hf hc hv hp
  have htwo' (i j : Fin n) (hij : i ≠ j) : ∃ r, Two f i j (g i) (g j) B r := by
    obtain ⟨r, hr2⟩ := htwo i j hij
    exact ⟨_, plane_to_two hc hv hp hr hr' htwoB hij hr2⟩
  refine ⟨g, fun i => ?_, htwo', fun hop i =>
    sections_of_raw hf hop (hsec hop).1 hB0 ((hsec hop).2 i)⟩
  obtain ⟨hco, hu, hn, hlog⟩ := hg i
  have hsmall := (coord_le hf i).trans he
  exact ⟨hco, one_anchors hlin hC hs hf hc hv i hu hn (by linarith) hlog hco hB'
    (le_min_iff.mp hsmall).1 ((le_div_iff₀' hb).mp (le_min_iff.mp hsmall).2)⟩

def tailConst (B : ℝ) := max 1 (max (jointConst B)
    (max (excessConst B) (dirConst B (fourthBound B))))

theorem from_profiles (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) {B : ℝ} (hB : 1 ≤ B) (h : Profiles f B) :
    Joint f (tailConst B) ∧ Overshoot f (tailConst B) ∧
    (Op f 1 → Directional f (tailConst B)) := by
  obtain ⟨g, hg, hr, hu⟩ := h
  have h1 : max (jointConst B) (max (excessConst B) (dirConst B (fourthBound B))) ≤
      tailConst B := le_max_right _ _
  simp only [max_le_iff] at h1
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨r, hj⟩ := hr i j hij
    exact (joint_bound hf hB (hg i).2 (hg j).2 hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.1 (coord_nn hf i)) (coord_nn hf j))
  · intro i
    exact (overshoot_one hf hB i (hg i).2 (hg i).1).trans
      (mul_le_mul_of_nonneg_right h1.2.1 (sq_nonneg _))
  intro hop i v
  have hb : 0 < B := by linarith
  have hd : 0 < fourthBound B := by unfold fourthBound tiltBound; positivity
  exact (directional_one hf hc hv hB i (hg i).2 hd (fourth_profile hB (hg i).2 (hu hop i)) v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.2.2 (coord_nn hf i)) (len2_nn v))

theorem tails_of_profiles (h : ProfileInput) : TailInput := by
  intro ρ hr hr'
  obtain ⟨τ, B, ht, hB, hp⟩ := h ρ hr hr'
  exact ⟨τ, tailConst B, ht, le_max_left _ _, fun hf hc hv hpair he =>
    from_profiles hf hc hv hB (hp hf hc hv hpair he)⟩

end Escape

/-- Theorem 1.5, v1.80. The same C and δ work for every positive dimension.
The constant c is absolute and applies to the unrestricted centered distance d. -/
theorem theorem_1_5 (linear : Escape.LinearTheorem) (pr : Escape.Projections)
    (quad : Escape.Poincare) (profiles : Escape.MarginalInput) (localTV : Escape.LocalTV) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ {f : Density n}, IsLaw f → Centered f → UnitVar f → Pair f ρ →
      escape f ≤ tv f (cube n) ∧ tv f (cube n) ≤ C * escape f ∧
      (escape f ≤ δ →
        (∑ i, coordEscape f i) ≤ 2 * escape f ∧
        (∑ i, coordEscape f i) + covError f ^ 2 ≤ C * escape f ∧
        G f ≤ C * escape f ∧ (EvenLaw f → c * d f ≤ G f)) := by
  have hl := Escape.tv_input linear
  have hs : Escape.ScalarInput := Escape.scalar_input linear pr
  have ht := Escape.tails_of_profiles (Escape.profile_input hl hs profiles)
  exact Escape.assemble hl hs (Escape.quadratic_input quad) (Escape.leading pr) ht localTV

end Diagonal
