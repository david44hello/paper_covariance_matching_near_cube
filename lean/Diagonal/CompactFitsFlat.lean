-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsFit
public import Diagonal.PathsLiftData

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {P ρ : ℝ}

/-- Produce the §4 background directly from the projection estimates.
Only the midpoint part of section transport is needed for the covariance
bound. This also works on all of the core when its endpoints approach
the two faces of the cube. -/
theorem background (hc : PathInputs C) (D : Source f A B H h)
    (hf : IsLaw f) (ho : OnCube f) (hH : 128 ≤ H)
    (hE : ∀ i, Nonempty (Expansion (marginal f i) A (zi B f i)))
    (hd : ∀ i, A*zi B f i ≤ 1/1024) : Nonempty (Background f A B H h) := by
  have hs : 1 ≤ 256*D.R := by linarith [D.large]
  have h1 (i) (t) (ht : t ∈ core (A*zi B f i)) : Directions (D.P i t) (256*D.R) := by
    apply section_directions hc hf ho (isOpen_lt continuous_abs continuous_const)
      (D.curvature i) (D.laws i) _ _ D.large D.op ht
    · intro x hx
      change |x| < 1-64*(A*zi B f i)
      linarith [hd i,abs_le.mpr hx]
    intro x hx
    change |x| < 1-64*(A*zi B f i) at hx
    have E := (hE i).some
    have hn := (abs_nonneg _).trans E.height
    have hu := E.core (by norm_num : (0:ℝ)<1/2) (by norm_num) (by linarith [hd i])
      (show |x| < 1-4*A/(1/2)*zi B f i by linarith)
    exact ⟨by linarith,(expansion_bounds E (by linarith [hd i]) (by linarith : |x| < 1)).2⟩
  let S (i) : Sections f i ((256*D.R)^2) :=
    ⟨core (A*zi B f i), isOpen_lt continuous_abs continuous_const,
      (D.curvature i).1.1,D.P i,D.laws i,fun _ ht => (h1 i _ ht).cov,D.g i,D.curvature i⟩
  refine ⟨⟨256*D.R,hs,D.size,S,fun _ => rfl,D.convex,?_,D.flat,
    fun i => D.op.linear D.large hH i,D.poincare⟩⟩
  intro i t ht
  exact (h1 i t (show |t| < 1-64*(A*zi B f i) by linarith [hd i])).centroid
    (h1 i 0 (show |(0:ℝ)| < 1-64*(A*zi B f i) by rw [abs_zero]; linarith [hd i]))
    (by linarith)

theorem aligned (hb : 4 ≤ B) (hc : PathInputs C)
    (hs : Poincare P) (hflat : FlatProjections B ρ) :
    CompactTests.FromPaths.AlignedBackground B ρ CompactTests.fixed := by
  intro A hA
  obtain ⟨H,s,ha,_,hs',ht,hh⟩ :=
    Lifting.section_data hs hb hflat CompactTests.fixed_test A 0 hA
  refine ⟨H,s,ha,hs',ht,?_⟩
  intro m f hf ho hρ hz he hd
  obtain ⟨D⟩ := hh f hf ho hρ hz he hd
  exact background hc D hf ho ht.size he hd

theorem with_test (hb : 4 ≤ B) (hc : PathInputs C)
    (hs : Poincare P) (hflat : FlatProjections B ρ) :
    CompactTests.FromPaths.WithTest B ρ CompactTests.fixed :=
  CompactTests.FromPaths.from_background hc OneDim.scalar one_pos hb
    (OneDim.marginalExpansion hb) (aligned hb hc hs hflat)

/-- Both regression conclusions from the §2 flatness estimate and the
two dimension-independent functional inequalities used in §§3–5. -/
theorem fits_of_flat (hb : 4 ≤ B) (hc : PathInputs C) (hP : 0 < P) (hs : Poincare P)
    (hflat : FlatProjections B (1/2)) : Fits B CompactTests.fixed :=
  fits hb hc (CompactTests.FromPaths.localInputs (with_test hb hc hs hflat)) hP hs

theorem diffuse_of_flat (hb : 4 ≤ B) (hc : PathInputs C) (hP : 0 < P) (hs : Poincare P)
    (hflat : FlatProjections B (1/2)) (hq : CompactTests.FromPaths.BoxFlatness B (1/2)) :
    Diffuse B :=
  diffuse hb hc (with_test hb hc hs hflat) hq hP hs

end Diagonal.CompactFits

