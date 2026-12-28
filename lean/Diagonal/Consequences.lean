-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Cost
public import Diagonal.CapCutsModel
public import Diagonal.CrossingZeroExample
public import Diagonal.PredictionCaps

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal
namespace Envelope

/-- The remaining results on block models in the Gaussian envelope proof. -/
structure BlockInputs (b : ℝ) : Prop where
  rotations : Rotations b
  clt : BlockCLT b
  orientations : OrientationPrep b
  regression : Regression b

theorem BlockInputs.models {b : ℝ} (hb : 0 < b) (h : BlockInputs b) : ModelInputs b :=
  Cuts.model_inputs h.rotations h.clt h.orientations h.regression (fun X => X.spectral_bound hb)

theorem full_envelope (hcomp : Compression) (h : ∀ b, 0 < b → BlockInputs b) :
    EnvelopeClaim :=
  envelope (fun b _ => Prediction.profile_cutoff b) hcomp (fun b hb => (h b hb).models hb)

end Envelope

namespace Transition

theorem full_profile (hu : Envelope.EnvelopeClaim) (hz : SmallCrossings) : ProfileClaim :=
  profile hu (fun _ hb _ => GaussianRows.rowComparison_of_nonneg hb.le) hz
    Crossing.cap_asymptotics Crossing.zero_rows Crossing.axis_limit

theorem full_criterion (hu : ProfileClaim) (hd : SpectralDirection) (hcompare : CompareCaps) :
    RigidityClaim :=
  rigidity_of_inputs hu hd hcompare Crossing.zero_moderate

theorem full_cost (hu : RigidityClaim) : PriceClaim := by
  intro b hb
  refine ⟨?_,Crossing.sharp_examples hb⟩
  intro f hf hd
  obtain ⟨A,ha⟩ := exists_near hf
  have h := (hu b hb f hf).2.2 A ha
  obtain ⟨u,hs,hdiag⟩ := h.1.mp hd
  exact localized_cost hf ha hs ((h.2 u hs).mp hdiag)

end Transition
end Diagonal
