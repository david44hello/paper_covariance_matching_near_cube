-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftChord
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Paths
open Transport Affinity

variable {n : ℕ}

/-- The covariance operator norm maximized on the closed chord, with
floor one. Written as the least common quadratic form bound. -/
def chordScale (A : ℝ → Law (Fin n)) (a b : ℝ) : ℝ :=
  sInf {Q : ℝ | 1 ≤ Q ∧ ∀ t ∈ Icc a b, CovBound (A t) Q}

theorem chordScale_spec (A : ℝ → Law (Fin n)) (a b : ℝ) :
    IsLeast {Q : ℝ | 1 ≤ Q ∧ ∀ t ∈ Icc a b, CovBound (A t) Q} (chordScale A a b) := by
  let M := {Q : ℝ | 1 ≤ Q ∧ ∀ t ∈ Icc a b, CovBound (A t) Q}
  have hM : (n:ℝ)+1 ∈ M :=
    ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),fun _ _ => Lifting.cube_variance _⟩
  have hn : M.Nonempty := ⟨_,hM⟩
  have hb : BddBelow M := ⟨1,fun _ hx => hx.1⟩
  have h1 : 1 ≤ sInf M := le_csInf hn (fun _ h => h.1)
  refine ⟨⟨h1,?_⟩,fun _ hx => csInf_le hb hx⟩
  intro t ht u
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (u j))).eq_or_lt with hz|hp
  · have h := hM.2 t ht u
    rw [← hz,mul_zero] at h ⊢
    exact h
  rw [← div_le_iff₀ hp]
  exact le_csInf hn (fun Q hQ => (div_le_iff₀ hp).mpr (hQ.2 t ht u))

/-- The full chord statement for a density. No section, regularity,
mass convergence or covariance witness needs to be supplied. -/
theorem interior_chord {C a b : ℝ} {f : Density (n+1)} {i : Fin (n+1)}
    (hp : Projection41 C) (hC : 0 ≤ C) (hf : IsLaw f) (ho : OnCube f)
    (ha : a ∈ interior {t | 0 < marginal f i t})
    (hb : b ∈ interior {t | 0 < marginal f i t}) (hab : a ≤ b) :
    ∃ S : Sections f i ((n:ℝ)+1), a ∈ S.I ∧ b ∈ S.I ∧
      ∃ P : Joint (Fin n), PathEstimate (S.A a) (S.A b) (S.A ((a+b)/2)) P
        (gap (potential f i) a b) (C * chordScale S.A a b * pathLength a b S.g ^ 2) := by
  obtain ⟨S,ha',hb'⟩ := Lifting.sections hf ho ha hb hab
  obtain ⟨hQ,hcov⟩ := (chordScale_spec S.A a b).1
  exact ⟨S,ha',hb',Lifting.chord_bound hp hC hf ho (le_add_of_nonneg_left (Nat.cast_nonneg _))
    S ha' hb' hab hQ hcov⟩

end Diagonal.Paths
