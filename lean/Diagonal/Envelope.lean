-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Transition
public import Diagonal.EnvelopeRows
public import Diagonal.EnvelopeRetention
public import Diagonal.EnvelopeConsequences
public import Diagonal.EnvelopeFlat
public import Diagonal.EnvelopeShift
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

/-- The fixed spectral cutoff estimate is a consequence of the omitted
moment representation and the large-eigenvalue estimates of §15. -/
def ProfileCutoff (b : ℝ) : Prop :=
  ∀ f : Laws, Regime f b → ∀ T : Bases,
    Tendsto (fun n => tv (f n) (reference (T n)) / d (f n)) atTop (𝓝 1) →
    Cutoff b (fun n => normalizedCov (f n) (T n))

theorem matched_difference {b : ℝ} (hb : 0 < b) (h : ProfileCutoff b)
    {f : Laws} (hf : Regime f b) :
    Tendsto (fun n => dc (f n) - ec (f n)) atTop (𝓝 0) := by
  obtain ⟨T,ht,hclose⟩ := near_reference hf
  obtain ⟨D,hD⟩ := expansion_of_cutoff hb (h f hf T ht)
  exact (comparison hf hb (T := T) (D := D) ⟨hclose,hD⟩).2

/-- Remaining block analysis for symmetric bodies. -/
structure ModelInputs (b : ℝ) : Prop where
  crossing : Crossings
  rotations : Rotations b
  clt : BlockCLT b
  orientation : OrientationPrep b
  regression : Regression b
  thin : ∀ {M B} (X : Cuts b M B), X.Thin
  pairOverlap : ∀ {M B} (X : Cuts b M B), X.PairOverlap
  displacement : ∀ {M B} (X : Cuts b M B), X.Displacement
  normalMoment : ∀ {M B} (X : Cuts b M B), X.AlongNormals
  spectral : ∀ {M B} (X : Cuts b M B), X.Spectral
  intersections : ∀ {M B} (X : Cuts b M B), X.MomentOverlap

theorem realizes_model {b : ℝ} (hb : 0 < b) (h : ModelInputs b) (M : GaussianModel) :
    Realizes b (F b M.p M.C) := by
  obtain ⟨B,hB⟩ := exact_partition M
  obtain ⟨X⟩ := make_cuts hb hB
  have ht := Cuts.tails_of_pairs hb (h.thin X) (h.pairOverlap X)
  have hr := Cuts.regime hb ht (h.displacement X)
  have hsum := Cuts.additivity hb ht (h.spectral X) (h.intersections X)
  have ha := Cuts.coordinates hb ht (h.normalMoment X) (h.spectral X) hsum
  exact ⟨X.laws, hr, X.uniform_sym, exact_limit hb h.crossing h.rotations h.clt
    h.orientation h.regression (fun _ p A _ z => gaussian_shift hb.le p A z) hr ha hB⟩

/-- Corollary in the positive profile range, assuming the §15 distance
estimate formulated in eventual form at the parameter in question. -/
theorem initial_eq {b : ℝ} (hb : 0 < b) (h : ModelInputs b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    (hprofile : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)) →
      ∀ f : Laws, Regime f b → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, dc (f n) ≤ 1 - Phi b + ε) :
    Psi b = Phi b := by
  obtain ⟨f,hf,_,ht⟩ := realizes_Psi hb.le (realizes_model hb h)
  refine le_antisymm (Psi_le_Phi hb.le) ?_
  by_contra! hlt
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  have hp := hprofile hm f hf (Phi b - c) (sub_pos.mpr hc')
  obtain ⟨n, hn, hn'⟩ := (hp.and (ht.eventually (gt_mem_nhds hc))).exists
  linarith

/-- The preceding corollary wired to the shared full statement of §15. -/
theorem initial_of_profile {b : ℝ} (hb : 0 < b) (h : ModelInputs b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    (hp : Transition.ProfileClaim) : Psi b = Phi b := by
  apply initial_eq hb h hm
  intro hm' f hf
  have hu := (hp b (Or.inr ⟨hb, hm'⟩)).1 f hf
  simpa only [Transition.upper, Transition.distance, Transition.cost, Transition.bound,
    ite_eq_right hb.ne'] using hu.1


end Envelope

open Envelope in
theorem envelope (hcut : ∀ b, 0 < b → ProfileCutoff b)
    (hcomp : Compression) (hmodel : ∀ b, 0 < b → ModelInputs b) : EnvelopeClaim := by
  refine ⟨fun b hb => ?_, growth⟩
  have H := hmodel b hb
  exact ⟨fun f hf => universal hb hf (hcut b hb f hf) hcomp H.crossing H.rotations H.clt,
    realizes_model hb H, realizes_Psi hb.le (realizes_model hb H), Psi_le_inf hb.le⟩

end Diagonal

