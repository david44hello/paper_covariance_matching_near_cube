-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.LocalInputs
public import Diagonal.FlatLimit
public import Diagonal.Models
public import Diagonal.Compression

@[expose] public section
noncomputable section
namespace Diagonal

/-- The analytic inputs of §§1–9 from the two results cited in §§3–4. -/
theorem local_estimates {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hP : 0 < P) (hp : Paths.Lifting.Poincare P) : LocalResults.AnalyticInputs 4 C :=
  LocalResults.from_flat hc hg hP hp fun _ ht ht' => FlatLimit.flatProjections le_rfl ht ht'

/-- Theorem 16.1, including the realization of every model. -/
theorem theorem_16_1 : Envelope.EnvelopeClaim :=
  Envelope.envelope_of_compression Envelope.compression

/-- The initial range does not depend on any equality criterion. -/
theorem profile_of_zero (hz : Transition.SmallCrossings) : Transition.ProfileClaim :=
  Transition.full_profile theorem_16_1 hz

end Diagonal
