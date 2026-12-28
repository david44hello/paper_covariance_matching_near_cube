-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityMatrix
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity


/-- Equation (4.2) on the fixed Euclidean ball needed in §6, written
for unnormalized sections. Only the estimate is an input. -/
def ProfileEstimate (B ρ : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∀ i, ∀ᵐ t, ∀ v : V m, N v ≤ 3 →
        2 * (∫ y, Real.exp (L v y) * sectionAt f i t y) ≤
          (1+e) * Real.exp (N v ^ 2 / 6)

theorem profile_mgf {B ρ : ℝ} (h : ProfileEstimate B ρ) : SectionMGF B ρ := by
  intro e he
  obtain ⟨δ,hδ,hh⟩ := h e he
  refine ⟨δ,hδ,?_⟩
  intro m f hf ho hp hz i
  filter_upwards [hh f hf ho hp hz i, ((split_integrable_iff f i).mpr hf.integrable).prod_right_ae]
    with t ht hi
  intro u hu a ha ha3
  constructor
  · have hc : Continuous (fun y => Real.exp (a * L u y)) := by unfold L; fun_prop
    have hne : (Q m).Nonempty := ⟨0,fun _ => by simp⟩
    obtain ⟨x,_,hx⟩ := (Q_body m).1.exists_isMaxOn hne hc.continuousOn
    refine (hi.const_mul (Real.exp (a * L u x))).mono'
      (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    change ‖Real.exp (a * L u y) * sectionAt f i t y‖ ≤
      Real.exp (a * L u x) * sectionAt f i t y
    by_cases hy : y ∈ Q m
    · have hy0 : 0 ≤ sectionAt f i t y := hf.nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hy0)]
      exact mul_le_mul_of_nonneg_right (hx hy) hy0
    have hy' : sectionAt f i t y = 0 :=
      ho _ (fun hy'' => hy (fun j => by simpa using hy'' (i.succAbove j)))
    simp [hy']
  · have hn : N (a • u) ≤ a := by
      unfold N
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq ha]
      exact mul_le_of_le_one_right ha hu
    have hl : ∀ y, L (a • u) y = a * L u y := by
      intro y
      simp only [L, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have h1 := ht (a • u) (hn.trans ha3)
    simp only [hl] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2) (by norm_num)


/-- Direct §6 interface when Lemma 5.2 is already available. Only the two
needed correlation cutoffs occur, and only (4.2) at the target cutoff. -/
theorem corrected_of_sections {B κ ρ : ℝ} (hρ : 0 < ρ)
    (hb : 4 ≤ B) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hs : Scalar κ) (hm : MarginalExpansion B)
    (hp : FlatProjections B ρ) (hp' : FlatProjections B (1/2))
    (hg : ProfileEstimate B ρ) (hd : Diffuse B) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, Bound B ρ c m := by
  have hslice := slice_control hs hk hb hρ hp'
  have ht := thin_boxes hs hk hb hm
  have he := box_estimates hs hk hk1 hb (profile_mgf hg) (prepare ht hp)
  exact corrected_bound hs hk hb hd hslice he

/-- The remaining analytic inputs from §§2, 4, 5. Both B and κ are
chosen before the dimension and the correlation parameter. -/
structure Earlier (B κ : ℝ) : Prop where
  large : 4 ≤ B
  positive : 0 < κ
  small : κ ≤ 1
  scalar : Scalar κ
  expansion : MarginalExpansion B
  projections : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → FlatProjections B ρ
  moments : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ProfileEstimate B ρ
  tests : ∃ (h : ℝ → ℝ) (H : ℝ), BoundedTest h H ∧
    Eval (fun t => h t * line t) 0 ∧ Eval (fun t => h t * t * line t) (1/3) ∧
    RectangleInputs B h ∧ Fits B h

theorem Earlier.bound {B κ : ℝ} (h : Earlier B κ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, Bound B ρ c m := by
  obtain ⟨_,_,htest,h0,hn,hrect,hr⟩ := h.tests
  have hm := test_means h.scalar h.positive h.large h.expansion htest h0 hn
  have he := recover_matrix h.scalar h.positive h.large hm hrect
  have hmeans := mean_control h.scalar h.positive h.large htest hn he hr
  have hd := diffuse_of_mean h.scalar h.positive h.large h.expansion hmeans
  exact corrected_of_sections hρ h.large h.positive h.small h.scalar h.expansion
    (h.projections ρ hρ hρ') (h.projections (1/2) (by norm_num) (by norm_num))
    (h.moments ρ hρ hρ') hd

end Affinity

/-- Theorem 1.3 of v1.80, conditional on the indicated earlier estimates.
All dimensions, including the empty cube, use the same constant. -/
theorem hellinger_of_affinity {B κ : ℝ} (h : Affinity.Earlier B κ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (f : Density m), IsLaw f → OnCube f →
      Pair f ρ → J f ≤ C * Z f := by
  obtain ⟨c,hc,hh⟩ := h.bound ρ hρ hρ'
  have hk := h.positive
  have hb : 0 < B-3 := by linarith [h.large]
  refine ⟨(1 + (B-3)/κ)/c, by positivity, ?_⟩
  intro m f hf ho hp
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  exact (hh m f hf ho hp).trans (Affinity.z_le h.scalar hk h.large hf ho)

end Diagonal

