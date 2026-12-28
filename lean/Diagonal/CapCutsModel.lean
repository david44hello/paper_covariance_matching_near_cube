-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCuts
public import Diagonal.Envelope

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts

/-- Supply the five cut fields and the crossing theorem to the existing
§16 assembly. The spectral and orientation inputs remain separate. -/
theorem model_inputs {b : ℝ}
    (rot : Rotations b) (clt : BlockCLT b) (orient : OrientationPrep b)
    (reg : Regression b) (spectral : ∀ {M B} (X : Cuts b M B), X.Spectral) :
    ModelInputs b where
  crossing := Transition.Crossing.crossings
  rotations := rot
  clt := clt
  orientation := orient
  regression := reg
  thin := fun X => X.thin_all
  pairOverlap := fun X => X.pair_overlap_all
  displacement := fun X => X.displacement_all
  normalMoment := fun X => X.along_normals_all
  spectral := spectral
  intersections := fun X => X.moment_overlap_all

end Diagonal.Envelope.Cuts
