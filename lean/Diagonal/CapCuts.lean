-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrder
public import Diagonal.CapCutsZero
public import Diagonal.CapCutsQuantile
public import Diagonal.CrossingZeroLocal

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

variable (X : Cuts b M B)

/-- The only geometric input to displacement is now a theorem. -/
theorem displacement_all : X.Displacement := by
  obtain ⟨C,hC,hr⟩ := Transition.Crossing.Local.exists_local_rows
  exact X.displacement hC hr

/-- Assemble the five simultaneous-cut estimates before applying the
spectral estimate. -/
theorem cap_estimates :
    X.Thin ∧ X.PairOverlap ∧ X.Displacement ∧ X.AlongNormals ∧ X.MomentOverlap :=
  ⟨X.thin_all, X.pair_overlap_all, X.displacement_all, X.along_normals_all, X.moment_overlap_all⟩

theorem distance_limit (hb : 0 < b) :
    Tendsto (fun n => d (X.laws n) / rate b n) atTop (𝓝 1) :=
  distance_ratio hb (X.tail_estimate hb) X.displacement_all

theorem model_regime (hb : 0 < b) : Regime X.laws b :=
  regime hb (X.tail_estimate hb) X.displacement_all

end Diagonal.Envelope.Cuts

namespace Diagonal.Transition.CapOrder

/-- Close the §13 comparison with the row estimate proved in the
crossing modules. The comparison is applied here to avoid an import cycle. -/
theorem rotation_unconditional : RotationClaim := by
  obtain ⟨C,hC,hr⟩ := Crossing.Local.exists_local_rows
  exact rotation hC hr

theorem sharpness_unconditional (a t : ℕ → ℝ) (A : Basis) (f : Family)
    (ha : small a) (h : TwoCapFamily a t A f) :
    ratio (fun n => d (f n)) a ∧
    (moderate a → ratio (fun n => G (f n)) (fun n => (4/5) * entropyScale (a n))) ∧
    Tendsto (fun n => G (f n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hr⟩ := Crossing.Local.exists_local_rows
  exact sharpness hC hr a t A f ha h

end Diagonal.Transition.CapOrder
