-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCuts
public import Diagonal.Shells
public import Diagonal.InitialUnit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal

theorem introductory :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ → ℝ, Transition.small a →
      ∃ K : ∀ n, Set (V n), (∀ n, SymmetricBody (K n)) ∧
        Transition.ratio (fun n => d (uniform (K n))) a ∧
        (∀ᶠ n in atTop, c * Transition.matchedOrder n (a n) ≤ dc (uniform (K n))) ∧
        (Tendsto (fun n => scale n (a n)) atTop atTop →
          Tendsto (fun n => dc (uniform (K n))) atTop (𝓝 1)) := by
  classical
  obtain ⟨c,C,hc,_,h⟩ := Transition.CapOrder.rotation_unconditional
  refine ⟨Match.Shells.matching.1,c,hc,?_⟩
  intro a ha
  obtain ⟨f,hf,_,hd,_,_,_,hlo,hes⟩ := h a ha
  let P := fun (n : ℕ) (K : Set (V n)) => SymmetricBody K ∧ f n = uniform K
  let K := fun n => if hi : ∃ K, P n K then hi.choose else Q n
  have hk (n) : SymmetricBody (K n) := by
    unfold K
    split
    · next hi => exact hi.choose_spec.1
    exact ⟨Q_body n,fun x => by simp [Q]⟩
  have he : ∀ᶠ n in atTop, f n = uniform (K n) := by
    filter_upwards [hf] with n hi
    have hp : ∃ K, P n K := hi
    unfold K
    rw [dite_eq_left hp]
    exact hp.choose_spec.2
  refine ⟨K,hk,?_,?_,?_⟩
  · unfold Transition.ratio at hd ⊢
    exact hd.congr' (he.mono fun n hn => by dsimp only; rw [hn])
  · filter_upwards [he,hlo] with n hn hl
    exact hn ▸ hl.1
  intro hs
  have hbig : Tendsto (fun n : ℕ => Real.sqrt n * a n * Real.log (Real.exp 1 / a n))
      atTop atTop := by
    apply tendsto_atTop_mono' _ _ hs
    filter_upwards [ha.1] with n hn
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hn.1.le)
    exact Real.log_le_log (by exact one_div_pos.mpr hn.1)
      (div_le_div_of_nonneg_right (Real.one_le_exp zero_le_one) hn.1.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hes hbig) tendsto_const_nhds
  · filter_upwards [he] with n hn
    rw [hn]
    exact Match.ec_le_dc (hk n).1.isLaw
  exact Eventually.of_forall fun n => Match.dc_le_one (hk n).1.isLaw

end Diagonal
