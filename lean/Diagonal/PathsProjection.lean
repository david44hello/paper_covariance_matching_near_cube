-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsTransport
public import Diagonal.PathsGlobal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

open Transport

variable {ι : Type} [Fintype ι]


def potential (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) :=
  -Real.log (2 * marginal f i t)

/-- Continuous-test specification of the actual normalized conditional law. -/
def Represents (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) (A : Law (Fin n)) : Prop :=
  0 < marginal f i t ∧ ∀ W : V n → ℝ, Continuous W →
    expect A (fun x => W (coords x)) = ∫ y, W y * cond f i t y

structure Sections (f : Density (n+1)) (i : Fin (n+1)) (R : ℝ) where
  I : Set ℝ
  op : IsOpen I
  interval : Convex ℝ I
  A : ℝ → Law (Fin n)
  laws : ∀ t ∈ I, Represents f i t (A t)
  cov : ∀ t ∈ I, CovBound (A t) R
  g : ℝ → ℝ
  curve : Curvature I (potential f i) g

variable {f : Density (n+1)} {i : Fin (n+1)} {R C : ℝ}

/-- Geometric approximation data. In the power approximation the
heights have density proportional to (1-F/(N+1))₊^(N+1).
The lift dimensions can start sufficiently far out along the sequence. -/
structure Lift (S : Sections f i R) (a b : ℝ) where
  N : ℕ → ℕ
  dim : Tendsto N atTop atTop
  A : ∀ k, ℝ → Law (Fin n ⊕ Fin (N k+1))
  V : ℕ → ℝ → ℝ
  g : ℕ → ℝ → ℝ
  r : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ r k
  family : ∀ k, UniformFamily a b (r k) (A k) (V k) (g k)
  sections : ∀ t ∈ Icc a b, TestLimit (fun k => horizontalLaw (A k t)) (S.A t)
  logvol : ∀ t ∈ Icc a b, Tendsto (fun k => V k t) atTop (𝓝 (potential f i t))
  neighborhood : ∃ J : Set ℝ, IsOpen J ∧ Icc a b ⊆ J ∧ J ⊆ S.I ∧
    (∀ k, J ⊆ (family k).I) ∧
    ∀ t ∈ J, Tendsto (fun k => V k t) atTop (𝓝 (potential f i t))
  bound : Tendsto r atTop (𝓝 R)

def Approximation : Prop :=
  ∀ {m : ℕ} {f : Density (m+1)} {i : Fin (m+1)} {R : ℝ},
    IsLaw f → OnCube f → 1 ≤ R → ∀ S : Sections f i R,
    ∀ a ∈ S.I, ∀ b ∈ S.I, a < b → Nonempty (Lift S a b)

/-- Closed partitions and weak convergence of the curvature measures
for a chosen approximation. -/
def Differentiation : Prop :=
  ∀ {m : ℕ} {f : Density (m+1)} {i : Fin (m+1)} {R : ℝ} {S : Sections f i R}
    {a b : ℝ}, a < b → a ∈ S.I → b ∈ S.I → ∀ D : Lift S a b,
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      Nonempty (CurvatureData (volume.restrict (Icc a b)) ν D.g S.g)

theorem section_path (hC : 0 ≤ C) (hp : Projection41 C)
    (hl : Approximation) (hd : Differentiation)
    (hf : IsLaw f) (ho : OnCube f) (hR : 1 ≤ R) (S : Sections f i R)
    {a b : ℝ} (ha : a ∈ S.I) (hb : b ∈ S.I) (hab : a ≤ b) :
    ∃ P : Joint (Fin n), PathEstimate (S.A a) (S.A b) (S.A ((a+b)/2)) P
      (gap (potential f i) a b) (C*R*pathLength a b S.g ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa only [show (a+a)/2 = a by ring] using point_chord (S.A a) (potential f i) S.g a C R
  obtain ⟨D⟩ := hl hf ho hR S a ha b hb hab
  obtain ⟨ν,hν,⟨H⟩⟩ := hd hab ha hb D
  exact conditional_path hab.le hC _ _ _ _ _ D.N
    (fun k => D.A k a) (fun k => D.A k b) (fun k => D.A k ((a+b)/2))
    D.V D.g D.r (D.sections a ⟨le_rfl,hab.le⟩) (D.sections b ⟨hab.le,le_rfl⟩)
    (D.sections _ ⟨by linarith,by linarith⟩) D.logvol D.bound D.nonneg ν H
    (fun k => hp _ _ _ hab (D.nonneg k) (D.family k))

end Diagonal.Paths
