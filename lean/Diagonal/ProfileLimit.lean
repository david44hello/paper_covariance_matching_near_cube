-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Initial
public import Diagonal.Transition
public import Diagonal.MatchAffine
public import Diagonal.Envelope
public import Diagonal.Rigidity
public import Diagonal.CapScale

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition

variable {f : Family} {b : ℝ}

theorem small_d (hf : Regime f b) : small (fun n => d (f n)) :=
  CapScale.small_of_pos (hf.1.mono fun _ h => h.2.2) hf.2.1

theorem positive_scale (hf : Regime f b) :
    ∀ᶠ n in atTop, 0 < dimensionless f n := by
  filter_upwards [(small_d hf).1, eventually_gt_atTop 0] with n h hn
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) h.1)
    (Real.log_pos (one_lt_one_div h.1 h.2))

theorem escape_le (hf : Regime f b) : leastEscape f b ≤ᶠ[atTop] distance f b := by
  filter_upwards [hf.1, positive_scale hf] with n h hp
  simp only [leastEscape, distance, cost]
  split
  · exact div_le_div_of_nonneg_right (Match.ec_le_dc h.1) hp.le
  · exact Match.ec_le_dc h.1

theorem upper_escape (hf : Regime f b) (hu : upper b (distance f b)) :
    upper b (leastEscape f b) := by
  intro ε hε
  exact (escape_le hf).trans (hu ε hε)

theorem attainment_of_lower {v w : ℕ → ℝ} (hu : upper b v)
    (hvw : w ≤ᶠ[atTop] v)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, bound b - ε ≤ w n) :
    attains b v ∧ attains b w := by
  have h1 : ∀ c, c < bound b → ∀ᶠ n in atTop, c < w n := by
    intro c hc
    filter_upwards [hl ((bound b-c)/2) (by linarith)] with n hn
    linarith
  have h2 : ∀ c, bound b < c → ∀ᶠ n in atTop, v n < c := by
    intro c hc
    filter_upwards [hu ((c-bound b)/2) (by linarith)] with n hn
    linarith
  refine ⟨tendsto_order.mpr ⟨?_, h2⟩, tendsto_order.mpr ⟨h1, ?_⟩⟩
  · intro c hc
    filter_upwards [h1 c hc, hvw] with n hn hw
    exact hn.trans_le hw
  · intro c hc
    filter_upwards [h2 c hc, hvw] with n hn hw
    exact hw.trans_lt hn

/-- The positive range of Theorem 15.1 follows from the general envelope
and the weighted row comparison. This uses no positive-range extremizer as
an input and no existence of an optimizer over finite matrices. -/
theorem positive_range (he : Envelope.EnvelopeClaim) (hb : 0 < b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    (hrow : GaussianRows.rowComparison b) :
    (∀ f : Family, Regime f b → upper b (distance f b) ∧ upper b (leastEscape f b)) ∧
    ∃ f : Family, UniformSymmetric f ∧ Regime f b ∧
      attains b (distance f b) ∧ attains b (leastEscape f b) := by
  obtain ⟨hlim,_,hex,_⟩ := he.1 b hb
  have hval := GaussianRows.envelope_eq hb.le hm hrow
  constructor
  · intro f hf
    have hu : upper b (distance f b) := by
      intro ε hε
      have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n => 1 - dc (f n)) :=
        isBoundedUnder_of_eventually_ge (hf.1.mono fun _ h => (Envelope.dc_range h.1).1)
      have hl : Phi b - ε < liminf (fun n => 1 - dc (f n)) atTop :=
        (sub_lt_self _ hε).trans_le (hval.ge.trans (hlim f hf).2)
      filter_upwards [eventually_lt_of_lt_liminf hl hlo] with n hn
      simp only [distance, cost, bound, ite_eq_right hb.ne']
      linarith
    exact ⟨hu,upper_escape hf hu⟩
  · obtain ⟨f,hf,hs,h⟩ := hex
    rw [hval] at h
    have hd : Tendsto (fun n => dc (f n)) atTop (𝓝 (1 - Phi b)) := by
      simpa only [sub_sub_cancel] using h.const_sub 1
    have ha : Tendsto (fun n => ec (f n)) atTop (𝓝 (1 - Phi b)) := by
      simpa only [sub_sub_cancel, sub_zero] using hd.sub (hlim f hf).1
    have heq (v : ℕ → ℝ) : cost f b v = v := by
      funext n
      simp only [cost, ite_eq_right hb.ne']
    refine ⟨f,hs,hf,?_,?_⟩
    · simpa only [attains, distance, heq, bound, ite_eq_right hb.ne'] using hd
    · simpa only [attains, leastEscape, heq, bound, ite_eq_right hb.ne'] using ha

/-- Finite spectral estimate after cutoff and removal of the Gaussian error
at b = 0. The column norms and trace constraints are kept explicit. -/
def SmallCrossings : Prop :=
  ∀ f : Family, Regime f 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ (k : ℕ) (w : V k) (u : Fin k → V n), (∀ j, 0 ≤ w j) ∧
      (∑ j, w j) ≤ 1 ∧ (∀ j, ∑ i, u j i ^ 2 = 1) ∧
      dc (f n) ≤ dimensionless f n *
        (RankOne.rowMean w u Finset.univ / Real.sqrt (6 * Real.pi) + ε)

theorem zero_upper (hz : SmallCrossings) (hf : Regime f 0) : upper 0 (distance f 0) := by
  intro ε hε
  filter_upwards [hz f hf ε hε, positive_scale hf] with n h hp
  obtain ⟨k,w,u,hw,hs,hu,hcost⟩ := h
  have hsq := (RankOne.rowMean_sq_le w hu Finset.univ).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := w) (fun i _ => hw i))
  have hr : RankOne.rowMean w u Finset.univ ≤ 1 := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)
    nlinarith only [hs,hsum,hsq]
  simp only [distance, cost, bound, ite_true]
  rw [div_le_iff₀ hp, mul_comm]
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _)) _) hp.le)

end Transition
end Diagonal
