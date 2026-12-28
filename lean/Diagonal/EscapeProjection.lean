-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeAssembly
public import Diagonal.EscapeEdge
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! The TV conclusion of Theorem 1.4 provides the endpoint anchors.
Its other conclusion implies the scalar variance bound on convex restrictions.
This replaces the two appeals to Lemma 2.1 without introducing another
stability result as an input. -/


/-- Prékopa applied to the restriction to a convex event, with the integral
identity defining the marginal. The restriction need not be closed. -/
def Projections : Prop :=
  ∀ {n m : ℕ} {f : Density n}, IsLaw f →
    ∀ s : Set (V n), MeasurableSet s → Convex ℝ s → 0 < mass f s →
    ∀ ι : Fin m ↪ Fin n, ∃ g : Density m, IsLaw g ∧
      ∀ φ : Density m, Measurable φ →
        (∫ x in s, φ (x ∘ ι) * f x) = mass f s * ∫ y, φ y * g y

theorem leading (pr : Projections) : Prekopa := by
  intro n f hf
  have h1 : mass f univ = 1 := by simpa [mass] using hf.mass
  obtain ⟨g, hg, h⟩ := pr hf univ MeasurableSet.univ (convex_univ)
    (by rw [h1]; norm_num) (⟨Fin.castSucc, Fin.castSucc_injective n⟩ : Fin n ↪ Fin (n+1))
  refine ⟨g, hg, ?_⟩
  intro φ hφ
  have hh := h φ hφ
  rw [setIntegral_univ, h1, one_mul] at hh
  exact hh

theorem tv_input (hl : LinearTheorem) : LinearInput := by
  intro ρ hr hr'
  obtain ⟨C, hc, h⟩ := hl ρ hr hr'
  refine ⟨C, hc, ?_⟩
  intro m hm g hg hcube hp
  have : NeZero m := ⟨by omega⟩
  exact (h g hg hcube hp).2

theorem scalar_var (hl : LinearTheorem) {g : Density 1} (hg : IsLaw g) (ho : OnCube g) :
    3 * cov g 0 0 ≤ 1 := by
  obtain ⟨C, hC, h⟩ := hl (1/2) (by norm_num) (by norm_num)
  have hp : Pair g (1/2) := fun i j hij => (hij (Subsingleton.elim i j)).elim
  have hnn : 0 ≤ linearError g := integral_nonneg fun _ => abs_nonneg _
  have hz := nonneg_of_mul_nonneg_right (hnn.trans (h g hg ho hp).1) hC
  simpa [Z, Matrix.trace, sub_nonneg] using hz

theorem event_projection (pr : Projections) (hf : IsLaw f)
    {s : Set (V n)} (hs : MeasurableSet s) (hcv : Convex ℝ s) (hpos : 0 < mass f s)
    (j : Fin n) (hsub : s ⊆ (tail j)ᶜ) :
    ∃ g : Density 1, IsLaw g ∧ OnCube g ∧
      ∀ φ : ℝ → ℝ, Measurable φ →
        (∫ x in s, φ (x j) * f x) = mass f s * ∫ y, φ (y 0) * g y := by
  let ι : Fin 1 ↪ Fin n := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨g, hg, hm⟩ := pr hf s hs hcv hpos ι
  have h1 (φ : ℝ → ℝ) (hφ : Measurable φ) :
      (∫ x in s, φ (x j) * f x) = mass f s * ∫ y in Q 1, φ (y 0) * g y := by
    have h := hm ((Q 1).indicator (fun y => φ (y 0)))
      ((hφ.comp (measurable_pi_apply 0)).indicator (closedQ 1).measurableSet)
    have he (y : V 1) : (Q 1).indicator (fun z => φ (z 0)) y * g y =
        (Q 1).indicator (fun z => φ (z 0) * g z) y := by
      by_cases hy : y ∈ Q 1 <;> simp [hy]
    simp_rw [he, integral_indicator (closedQ 1).measurableSet] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    have hm' : (x ∘ ι) ∈ Q 1 := fun _ => le_of_not_gt (hsub hx)
    rw [indicator_of_mem hm']
    rfl
  have h2 : mass g (Q 1) = 1 := by
    have h := h1 (fun _ => 1) measurable_const
    simp only [one_mul] at h
    exact mul_left_cancel₀ hpos.ne' (show mass f s * mass g (Q 1) = mass f s * 1 by
      rw [mul_one]; exact h.symm)
  have hp : 0 < mass g (Q 1) := by rw [h2]; norm_num
  refine ⟨keep g, keep_law hg hp, keep_cube g, fun φ hφ => ?_⟩
  have h := keep_integral hp (fun y => φ (y 0))
  rw [h2, one_mul] at h
  rw [h, h1 φ hφ]

theorem scalar_input (hl : LinearTheorem) (pr : Projections) : ScalarInput := by
  intro n f hf s hs hcv j hsub
  rcases (mass_nn hf s).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]
    positivity
  obtain ⟨g, hg, ho, hm⟩ := event_projection pr hf hs hcv hpos j hsub
  let m := mean g 0
  have h1 : moment f s j = mass f s * m := hm (fun t => t) measurable_id
  have h2 : (∫ x in s, (x j - m)^2 * f x) = mass f s * cov g 0 0 := by
    rw [hm (fun t => (t - m)^2) (by fun_prop)]
    simp only [cov, Matrix.of_apply, m, Pi.sub_apply, pow_two]
  have h3 (x : V n) : (x j - m)^2 * f x = x j ^ 2 * f x - (2*m)*(x j*f x) + m^2*f x := by ring
  have hi : Integrable (fun x => x j * f x) := by
    apply (hf.integrable.add (hf.finiteMoments j)).mono'
      ((measurable_pi_apply j).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
    filter_upwards with x
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x), Pi.add_apply]
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (show |x j| ≤ 1 + x j ^ 2 by
      nlinarith [sq_nonneg (|x j| - 1), sq_abs (x j)]) (hf.nonneg x)
  simp_rw [h3] at h2
  have a := (hf.finiteMoments j).integrableOn (s := s)
  have b := (hi.const_mul (2*m)).integrableOn (s := s)
  have c := (hf.integrable.const_mul (m^2)).integrableOn (s := s)
  rw [integral_add (a.sub' b) c, integral_sub a b, integral_const_mul, integral_const_mul] at h2
  change sqMom f s j - (2*m) * moment f s j + m^2 * mass f s = _ at h2
  rw [h1] at h2 ⊢
  have he : sqMom f s j = mass f s * cov g 0 0 + mass f s * m ^ 2 := by linarith only [h2]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (scalar_var hl hg ho) (sq_nonneg (mass f s))]

end Escape
end Diagonal
