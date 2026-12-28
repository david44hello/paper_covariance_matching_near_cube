-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.ShapeDirection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape
open Transition
variable {n : ℕ} {F : Family} {A : Basis} {D : Envelope.Matrices}

def uniformWeights (n : ℕ) : V n := fun _ => 1 / (n:ℝ)
theorem uniform_mass (hn : 0 < n) : (∑ i, uniformWeights n i) ≤ 1 := by
  simp only [uniformWeights,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem uniform_size (D : Sq n) :
    size (uniformWeights n) D = Correction.rows D / Real.sqrt n := by
  simp only [size,uniformWeights,Real.sqrt_div zero_le_one,Real.sqrt_one,
    ← Finset.mul_sum,Correction.rows]
  ring

def ZeroUpper : Prop :=
  ∀ {f : Family} {A : Basis}, Regime f 0 → Near f A → ∀ D : Envelope.Matrices,
    (∀ᶠ n in atTop, Good (reframe f A n) (D n)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, dc (f n) ≤ dimensionless f n *
      ((Correction.rows (D n) / Real.sqrt n) / Real.sqrt (6 * Real.pi) + ε)

theorem small_crossings (hz : ZeroUpper) : SmallCrossings := by
  intro f hf ε hε
  obtain ⟨A,hA⟩ := exists_near hf
  obtain ⟨D,hD⟩ := exist_good hf hA
  filter_upwards [hD,hz hf hA D hD ε hε] with n hn hu
  obtain ⟨U,w,hU,hU',he,hw,ht⟩ := Envelope.psd_eigenbasis hn.1
  refine ⟨n,w,fun j i => U i j,hw,ht.le.trans hn.2.1,col_sq hU',?_⟩
  have h : RankOne.rowMean w (fun j i => U i j) Finset.univ =
      Correction.rows (D n) / Real.sqrt n := by
    simp only [RankOne.rowMean,Correction.rows,row_spectrum hU he]
  rw [h]
  exact hu

theorem zero_large (hz : ZeroUpper) (hf : Regime F 0) (ha : Near F A)
    (hd : ∀ᶠ n in atTop, Good (reframe F A n) (D n))
    (he : attains 0 (distance F 0)) : Large D := by
  intro δ hδ
  let c := Real.sqrt (6 * Real.pi)
  have hc : 0 < c := by unfold c; positivity
  let ε := δ/(8*c)
  have hε : 0 < ε := by unfold ε; positivity
  have hδ' : ε*c = δ/8 := by unfold ε; field_simp
  have hl : Tendsto (fun n => dc (F n) / dimensionless F n) atTop (𝓝 (1/c)) := by
    unfold attains distance cost bound at he
    simpa only [ite_true] using he
  filter_upwards [hd,positive_scale hf,eventually_gt_atTop 0,hz hf ha D hd ε hε,
    hl.eventually_const_lt (sub_lt_self _ hε)] with n hD hp hn hu hl'
  obtain ⟨v,hv,hv'⟩ := signed_value (p := uniformWeights n) hn hD.1 hD.2.1
    (fun _ => by unfold uniformWeights; positivity) (uniform_mass hn)
  refine ⟨v,fun i => ?_,?_⟩
  · rw [hv,uniformWeights,Real.sqrt_div zero_le_one,Real.sqrt_one]
  rw [uniform_size] at hv'
  have hu' : dc (F n) / dimensionless F n ≤ (Correction.rows (D n) / Real.sqrt n) / c + ε :=
    (div_le_iff₀' hp).mpr hu
  have hr : 1/c - ε ≤ (Correction.rows (D n) / Real.sqrt n) / c + ε := hl'.le.trans hu'
  have hr' := mul_le_mul_of_nonneg_right hr hc.le
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hc.ne'] at hr'
  linarith only [hr',hv',hδ']

end Diagonal.Shape
