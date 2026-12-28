-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeGaussian
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope


/-- All dimensions, even for nonmonotone validity thresholds. The selector
takes the largest available index up to n and tends to infinity. -/
theorem slow_choice {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, P (j n) n := by
  classical
  let j (n : ℕ) := Nat.findGreatest (fun m => P m n) n
  refine ⟨j, tendsto_atTop.2 ?_, ?_⟩
  · intro i
    filter_upwards [eventually_ge_atTop i, h i] with n hin hp
    exact Nat.le_findGreatest hin hp
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P := fun m => P m n) (Nat.zero_le n) hn

theorem realizes_of_approx {b a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x, |x - a| < ε ∧ Realizes b x) :
    Realizes b a := by
  let e := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep (j : ℕ) : 0 < e j := by unfold e; positivity
  choose x hx hx' using fun j => h (e j) (hep j)
  unfold Realizes at hx'
  choose f hf hu ht using hx'
  let P (j n : ℕ) :=
    (IsLaw (f j n) ∧ Centered (f j n) ∧ 0 < d (f j n)) ∧
    (∃ K : Set (V n), SymmetricBody K ∧ f j n = uniform K) ∧
    dist (d (f j n)) 0 < e j ∧ dist (scale n (d (f j n))) b < e j ∧
    dist (1 - dc (f j n)) a < e j + e j
  have hp (j : ℕ) : ∀ᶠ n in atTop, P j n := by
    filter_upwards [(hf j).1, hu j,
      Metric.tendsto_nhds.mp (hf j).2.1 _ (hep j),
      Metric.tendsto_nhds.mp (hf j).2.2 _ (hep j),
      Metric.tendsto_nhds.mp (ht j) _ (hep j)] with n hf' hu' hd' hs' ht'
    exact ⟨hf', hu', hd', hs', (dist_triangle _ (x j) _).trans_lt
      (add_lt_add ht' (by rw [Real.dist_eq]; exact hx j))⟩
  obtain ⟨j, hj, hchosen⟩ := slow_choice hp
  have hzero := he.comp hj
  have hzero' : Tendsto (fun n => e (j n) + e (j n)) atTop (𝓝 0) := by
    simpa only [zero_add, Function.comp_apply] using hzero.add hzero
  refine ⟨fun n => f (j n) n, ⟨hchosen.mono fun _ hn => hn.1,
    Metric.tendsto_nhds.mpr ?_, Metric.tendsto_nhds.mpr ?_⟩,
    hchosen.mono fun _ hn => hn.2.1, Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    filter_upwards [hchosen, hzero.eventually (gt_mem_nhds hε)] with n hn hne
    exact hn.2.2.1.trans hne
  · intro ε hε
    filter_upwards [hchosen, hzero.eventually (gt_mem_nhds hε)] with n hn hne
    exact hn.2.2.2.1.trans hne
  · intro ε hε
    filter_upwards [hchosen, hzero'.eventually (gt_mem_nhds hε)] with n hn hne
    exact hn.2.2.2.2.trans hne

theorem realizes_Psi {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ M : GaussianModel, Realizes b (F b M.p M.C)) : Realizes b (Psi b) := by
  apply realizes_of_approx
  intro ε hε
  obtain ⟨M, hM⟩ := exists_lt_of_ciInf_lt (f := fun M : GaussianModel => F b M.p M.C)
    (show Psi b < Psi b + ε from lt_add_of_pos_right _ hε)
  refine ⟨_, ?_, h M⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Psi_le_F hb M))]
  linarith

end Envelope
end Diagonal
