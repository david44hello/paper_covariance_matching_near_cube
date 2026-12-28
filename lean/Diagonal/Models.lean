-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Consequences
public import Diagonal.Rotations
public import Diagonal.BlockLimit
public import Diagonal.Orientation

@[expose] public section
noncomputable section
namespace Diagonal.Envelope

theorem block_models {b : ℝ} (hb : 0 < b) : BlockInputs b :=
  ⟨Correction.rotations hb,block_clt hb.le,orientation_prep hb,regression hb.le⟩

theorem envelope_of_compression (hc : Compression) : EnvelopeClaim :=
  full_envelope hc fun _ hb => block_models hb

end Diagonal.Envelope
