-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OrientationRows
public import Diagonal.OrientationLimit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace Diagonal.Envelope
open Matrix
open LogConcaveEntropy278.Affine (mat)
open Diagonal.Transition.CapOrder (err sumDiag)

theorem Orientation.gram_identity {n : ℕ} (A : Frame n) :
    mat A - 1 + (mat A - 1)ᵀ + (mat A - 1) * (mat A - 1)ᵀ = err A := by
  rw [err,transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  abel

/-- Geometric preparation for the upper bound over arbitrary orientations
in an exact block model, §16. -/
theorem orientation_prep {b : ℝ} (hb : 0 < b) : OrientationPrep b := by
  intro M B hB f T _hf ha N hN A hm hhit
  obtain ⟨ε,hε,hh⟩ := hhit
  obtain ⟨R,K,hK,heq,hg,hk⟩ := Orientation.select_frames hb ha.2 hN A hm hε hh
  let P (i : ℕ) := mat (R i) - 1
  have hgram : ∀ᶠ i in atTop, P i + (P i)ᵀ + P i * (P i)ᵀ =
      normalizedCov (f (N i)) (T (N i)) - 1 :=
    hg.mono fun i hi => (Orientation.gram_identity (R i)).trans hi
  have hd : Tendsto (fun i => sumDiag (R i)) atTop (𝓝 0) := by
    apply ((Orientation.diagonal_zero hb ha.2).comp hN).congr'
    filter_upwards [hg] with i hi
    rw [Function.comp_apply,sumDiag,hi]
  obtain ⟨s,W,hs,hV,hlim⟩ := Orientation.projection_limit hb hB hN ha.2 hgram hK hk
  refine ⟨s,fun i => (R (s i)).trans (T (N (s i))),W,hs,hs.eventually heq,?_⟩
  dsimp only
  simp only [Orientation.perturb_back]
  exact ⟨Orientation.regular (N := N ∘ s) (hN.comp hs) (fun i => R (s i))
    (hd.comp hs) (hs.eventually hk),hV,hlim⟩

end Diagonal.Envelope
