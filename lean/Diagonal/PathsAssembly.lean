-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsAbsorb
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

structure PathInputs (C : ℝ) : Prop where
  large : 1 ≤ C
  projection : Projection41 C
  approximate : Approximation
  differentiate : Differentiation

variable {f : Density (n+1)} {s C H B ρ : ℝ}

theorem PathInputs.chords (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hs : 1 ≤ s) {i : Fin (n+1)} {e : ℝ} (D : Row f i s e) : Chords D C :=
  fun _ ha _ hb hab => section_path (by linarith [hc.large]) hc.projection hc.approximate
    hc.differentiate hf ho (by nlinarith) D.S ha hb hab

/-- Scale and one-dimensional data before using the path estimate.
The norm in size is an upper bound involving the actual covariance
matrix, with no restriction on the size of its off-diagonal part. -/
structure Data (f : Density (n+1)) (B H : ℝ) where
  s : ℝ
  large : 1 ≤ s
  size : s^2 ≤ H * (1+Real.sqrt (rows (fun i j => cov f i j)))
  e : V (n+1)
  sum : energy e ≤ H * z B f
  D : ∀ i, Row f i s (e i)
  h : ℝ → ℝ
  tests : Tests f s H e D h

def LocalInputs (B ρ : ℝ) : Prop :=
  ∃ H δ : ℝ, 1 ≤ H ∧ 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      Nonempty (Data f B H)

theorem Data.bounds (d : Data f B H) (hf : IsLaw f) (ho : OnCube f)
    (hc : PathInputs C) (hz : offCost H C * (H * z B f) ≤ 1) :
    rows (fun i j => cov f i j) ≤ offCost H C * (2*H)^2 * H * z B f ∧
    ∃ v, Oscillation f v ∧ N v ^ 2 ≤ testCost H C * (2*H)^2 * H * z B f := by
  have hC := hc.large
  have hH := d.tests.Large
  have ho' : 0 ≤ offCost H C := by unfold offCost; positivity
  have ht : 0 ≤ testCost H C := by unfold testCost; positivity
  have hp := fun i => hc.chords hf ho d.large (d.D i)
  have h1 := off_diagonal hf ho d.large hC hp d.tests
  have hs := scale_bound d.large hH ho' (energy_nn d.e)
    ((mul_le_mul_of_nonneg_left d.sum ho').trans hz) h1 d.size
  have h2 (a : ℝ) (ha : 0 ≤ a) :
      a*d.s^2*energy d.e ≤ a*(2*H)^2*H*z B f := by
    rw [mul_assoc (a*(2*H)^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs ha) d.sum (energy_nn _) (by positivity)
  obtain ⟨v,hv,hv'⟩ := osc_budget hf ho d.large hC hp d.tests
  exact ⟨h1.trans (h2 _ ho'),v,hv,hv'.trans (h2 _ ht)⟩

/-- The two conclusions before removing the truncation. -/
theorem uniform_bounds (hc : PathInputs C) (hi : LocalInputs B ρ) :
    ∃ δ A T : ℝ, 0 < δ ∧ 0 < A ∧ 0 < T ∧
      ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ →
        z B f ≤ δ → rows (fun i j => cov f i j) ≤ A*z B f ∧
          ∃ v, Oscillation f v ∧ N v ^ 2 ≤ T*z B f := by
  obtain ⟨H,δ,hH,hδ,h⟩ := hi
  have h0 : 0 < H := by linarith
  have h1 : 0 < C := by linarith [hc.large]
  have h2 : 0 < offCost H C := by unfold offCost coeff; positivity
  have h3 : 0 < testCost H C := by unfold testCost; positivity
  refine ⟨min δ (1/(offCost H C * H)),offCost H C*(2*H)^2*H,testCost H C*(2*H)^2*H,
    by positivity,by positivity,by positivity,?_⟩
  intro m f hf ho hp hz
  obtain ⟨d⟩ := h f hf ho hp (hz.trans (min_le_left _ _))
  exact d.bounds hf ho hc (by rw [← mul_assoc]; exact
    (le_div_iff₀' (mul_pos h2 h0)).mp (hz.trans (min_le_right _ _)))

theorem vanish (hc : PathInputs C) (hi : LocalInputs B ρ) : Vanishing B ρ := by
  obtain ⟨δ,_,T,hδ,_,hT,hh⟩ := uniform_bounds hc hi
  intro ε hε
  refine ⟨min δ (ε^2/T),by positivity,?_⟩
  intro m f hf ho hp hz
  obtain ⟨v,hv,hv'⟩ := (hh f hf ho hp (hz.trans (min_le_left _ _))).2
  exact ⟨v,hv,le_of_sq_le_sq (hv'.trans ((le_div_iff₀' hT).mp
    (hz.trans (min_le_right _ _)))) hε.le⟩

theorem profile_estimate (hc : PathInputs C) (hp : Prekopa) (hi : LocalInputs B ρ) :
    ProfileEstimate B ρ :=
  profile_of_vanishing hp (vanish hc hi)

theorem section_moments (hc : PathInputs C) (hp : Prekopa)
    (hi : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → LocalInputs B ρ) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ProfileEstimate B ρ :=
  fun ρ h₁ h₂ => profile_estimate hc hp (hi ρ h₁ h₂)

end Diagonal.Paths
