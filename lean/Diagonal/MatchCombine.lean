-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Match
public import Diagonal.Escape
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

theorem from_escape (h : Escape.Conclusion) : EscapeBounds := by
  obtain ⟨_, _, he⟩ := h
  intro ρ hl hu
  obtain ⟨C, δ, hc, hd, hit⟩ := he ρ hl hu
  refine ⟨δ, C, hd, hc, ?_⟩
  intro m hm g hg h0 hv hp ht
  have hh := hit hm hg h0 hv hp
  exact ⟨hh.2.1, (hh.2.2 ht.le).2.2.1⟩

theorem from_local (h : Escape.LocalTV) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ EvenGapLower δ L := by
  obtain ⟨c, r, hc, hr, he⟩ := h
  refine ⟨r, c⁻¹, hr, inv_pos.mpr hc, ?_⟩
  intro m hm g hg hv hd
  rw [le_inv_mul_iff₀ hc]
  exact he hm hg (even_centered hv) hv hd.le

theorem full_comparison (h : Escape.Conclusion) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      ec g ≤ dc g ∧ dc g ≤ C * ec g := by
  obtain ⟨_, _, he⟩ := h
  obtain ⟨C, _, hc, _, hit⟩ := he (1/2) (by norm_num) (by norm_num)
  refine ⟨C, hc, ?_⟩
  intro m hm g hg h0
  refine compare_escape ?_ hm hg h0
  intro n hn f hf hfc hfi
  have hh (i j : Fin n) : 3 * cov f i j = (1 : Mat n) i j :=
    congrArg (fun A : Mat n => A i j) hfi
  have hv : UnitVar f := by
    intro i
    have h := hh i i
    rw [Matrix.one_apply_eq] at h
    linarith
  have hp : Pair f (1/2) := by
    intro i j hij
    have h := hh i j
    rw [Matrix.one_apply_ne hij] at h
    rw [show cov f i j = 0 by linarith, abs_zero]
    positivity
  exact (hit hn hf hfc hv hp).2.1

namespace Retained

open Escape

variable {K : Set (V n)}

theorem cube_mass {S : Set (V n)} (hs : S ⊆ Q n) (hm : MeasurableSet S) :
    mass (cube n) S = fraction S := by
  have he : (∫ x in S, cube n x) = ∫ _ in S, ((2:ℝ)^n)⁻¹ :=
    setIntegral_congr_fun hm (fun _ hx => cube_eq_on (hs hx))
  rw [mass, he, setIntegral_const, smul_eq_mul, fraction]

theorem score_diag {S : Set (V n)} (hs : S ⊆ Q n) (hm : MeasurableSet S) (i : Fin n) :
    score S i i = 3 * sqMom (cube n) S i - mass (cube n) S := by
  have he : score S i i = ∫ x in S, 3 * (x i ^ 2 * cube n x) - cube n x := by
    simp only [score, Matrix.of_apply, Matrix.one_apply_eq]
    apply setIntegral_congr_fun hm
    intro x hx
    dsimp only
    rw [cube_eq_on (hs hx)]
    ring
  have h := (int_sq (cube_centered n) (cube_var n) i).integrableOn (s := S)
  rw [he, integral_sub (h.const_mul 3) (cube_isLaw n).integrable.integrableOn, integral_const_mul]
  rfl

theorem mean_mass (S : Set (V n)) (hm : MeasurableSet S) :
    3 * len2 (moment (cube n) S) ≤ 2 * mass (cube n) S * (1 - mass (cube n) S) := by
  have hc := cube_isLaw n
  have hv := cube_var n
  have hz := cube_centered n
  have hb (T : Set (V n)) :
      len2 (moment (cube n) T) ≤ mass (cube n) T * (1/3) := by
    apply event_mean hc hz hv _ (by norm_num)
    intro v
    have h := setIntegral_le_integral (s := T) (int_proj_sq hc hz hv v)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hc.nonneg x))
    refine h.trans_eq ?_
    change (∫ x, lin v x ^ 2 * cube n x) = _
    rw [cube_second]
    unfold len2
    ring
  have h0 := mass_nn hc S
  have he : mass (cube n) S + mass (cube n) Sᶜ = 1 :=
    (integral_add_compl hm hc.integrable).trans hc.mass
  have h1 : mass (cube n) S ≤ 1 := by linarith [mass_nn hc Sᶜ]
  have h2 : len2 (moment (cube n) Sᶜ) = len2 (moment (cube n) S) := by
    apply Finset.sum_congr rfl
    intro i _
    have ht : moment (cube n) S i + moment (cube n) Sᶜ i = 0 := by
      have hy : mean (cube n) i = 0 := congrFun hz _
      exact (integral_add_compl hm (int_one hc hz hv i)).trans hy
    rw [show moment (cube n) Sᶜ i = -moment (cube n) S i by linarith, neg_sq]
  have ht := hb Sᶜ
  rw [h2] at ht
  rcases le_total (mass (cube n) S) (1/2) with h|h
  · nlinarith [hb S, mul_le_mul_of_nonneg_left h h0]
  · nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h1)]

theorem negative_parts {C : ℝ} (hC : 2 ≤ C) (hs : ScalarInput) : NegativeParts C := by
  intro m L hL
  let S := Q m ∩ L
  let p := mass (cube m) S
  let H := score (Q m \ L)
  have hm : MeasurableSet S := (Q_body _).1.measurableSet.inter hL.1.measurableSet
  have hs' : S ⊆ Q m := inter_subset_left
  have heq : fraction (Q m \ L) = 1 - p := by
    have hv := integral_inter_add_sdiff hL.1.measurableSet
      ((cube_isLaw m).integrable.integrableOn (s := Q m))
    change mass (cube m) S + mass (cube m) (Q m \ L) = mass (cube m) (Q m) at hv
    rw [cube_mass sdiff_subset ((Q_body _).1.measurableSet.diff hL.1.measurableSet),
      cube_mass (Subset.refl _) (Q_body _).1.measurableSet] at hv
    have hq : fraction (Q m) = 1 := by
      rw [fraction, volume_Q, mul_inv_cancel₀ (by positivity)]
    unfold p
    linarith
  have hscore (i : Fin m) : -H i i = 3 * sqMom (cube m) S i - p := by
    rw [← show mass (cube m) S = p by rfl, ← score_diag hs' hm]
    let g := fun x : V m => (3 * (x i * x i) - (1 : Mat m) i i) * ((2 : ℝ)^m)⁻¹
    have hg : Continuous g := by unfold g; fun_prop
    have he := integral_inter_add_sdiff (μ := volume) hL.1.measurableSet
      (hg.continuousOn.integrableOn_compact (Q_body m).1)
    change score S i i + H i i = score (Q m) i i at he
    have hz : score (Q m) = 0 := by
      rw [score_diff (Q_body m), sub_self]
    rw [hz, Matrix.zero_apply] at he
    linarith
  have hp : 0 ≤ p := mass_nn (cube_isLaw _) S
  have ha : 0 ≤ fraction (Q m \ L) := by unfold fraction; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC ha)
  rw [heq]
  change (∑ i, max 0 (-H i i)) ≤ _
  rcases hp.eq_or_lt with hz|hp'
  · have hz' := (integral_eq_zero_iff_of_nonneg (μ := volume.restrict S)
      (cube_isLaw m).nonneg (cube_isLaw m).integrable.integrableOn).mp hz.symm
    have hzero (i : Fin m) : sqMom (cube m) S i = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hz'] with x hx
      simp [hx])
    simp [hscore, hzero, ← hz]
  have hb (i : Fin m) : p * max 0 (-H i i) ≤ 3 * moment (cube m) S i ^ 2 := by
    rw [mul_max_of_nonneg _ _ hp, mul_zero, hscore]
    refine max_le (by positivity) ?_
    exact hs (cube_isLaw m) S hm ((Q_body _).2.1.inter hL.2.1) i
      (fun x hx => not_lt.mpr (hx.1 i))
  apply le_of_mul_le_mul_left _ hp'
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [← Finset.mul_sum]
  have ht := mean_mass S hm
  change 3 * len2 (moment (cube m) S) ≤ p * (2 * (1-p))
  unfold p
  linarith

end Retained

end Match

open Match

/-- Theorem 12.1 using the same one-dimensional, projection and local
entropy inputs as the proof of Theorem 1.5. -/
theorem theorem_12_1 {p : Params} (hC : 2 ≤ p.C) (hs : p.Slices)
    (hm : MeanBound p.C) (linear : Escape.LinearTheorem) (pr : Escape.Projections)
    (quad : Escape.Poincare) (profiles : Escape.MarginalInput) (localTV : Escape.LocalTV) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) := by
  have neg : NegativeParts p.C := Retained.negative_parts hC (Escape.scalar_input linear pr)
  have esc := from_escape (theorem_1_5 linear pr quad profiles localTV)
  obtain ⟨_, _, hd, hl, ht⟩ := from_local localTV
  exact theorem12_1 hs neg hm esc hd hl ht

namespace Match

end Match
end Diagonal

