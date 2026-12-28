-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsPaths
public import Diagonal.CompactTestsEndpoint
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

namespace FromPaths
open Diagonal.Paths
variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
  {s e C H B ρ κ : ℝ} {h : ℝ → ℝ}

/-- The local §4 data for the same scalar test in every dimension. -/
def WithTest (B ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ H δ : ℝ, 1 ≤ H ∧ 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∃ d : Data f B H, d.h = h

theorem localInputs (ht : WithTest B ρ h) : LocalInputs B ρ := by
  obtain ⟨H,δ,hH,hδ,hh⟩ := ht
  refine ⟨H,δ,hH,hδ,?_⟩
  intro m f hf ho hp hz
  obtain ⟨d,_⟩ := hh f hf ho hp hz
  exact ⟨d⟩

/-- §2 projection data, with the equality of the conditional first moments
written out to connect the scalar slices to §4. -/
def FlatPairs (B ρ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∃ F : Fin (m+1) → Fin (m+1) → ℝ → ℝ → ℝ,
      ∀ i (j : Fin m), F (i.succAbove j) i = (fun x y => F i (i.succAbove j) y x) ∧
        ∃ q : Projection f i (i.succAbove j) (F i (i.succAbove j)),
          ∀ t, |t| ≤ 3/4 → (q.slice t).mean = mean (cond f i t) j

theorem mass_bounds (d : Data f B H) (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hz : H * z B f ≤ (1/128)^2) (hz' : offCost H C * (H * z B f) ≤ 1) :
    (∀ i, d.e i ≤ 1/128) ∧ d.s^2 ≤ (2*H)^2 ∧
    (∑ i, N (d.D i).slope ^ 2) ≤ 1024 * (coeff H C*d.s)^2 * Diagonal.Paths.energy d.e := by
  have ht := fun i => hc.chords hf ho d.large (d.D i)
  have hC := hc.large
  have hH := d.tests.Large
  have hA : 0 ≤ offCost H C := by unfold offCost; positivity
  refine ⟨?_,scale_bound d.large hH hA (Diagonal.Paths.energy_nn d.e)
    ((mul_le_mul_of_nonneg_left d.sum hA).trans hz')
    (off_diagonal hf ho d.large hC ht d.tests) d.size,
    slopes hf ho d.large hC ht d.tests⟩
  intro i
  refine le_of_sq_le_sq (le_trans ?_ (d.sum.trans hz)) (by norm_num)
  exact Finset.single_le_sum (f := fun j => d.e j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

def factor (H C : ℝ) := (10000*(coeff H C)^2 + 14000000) * (2*H)^2 * H

theorem joint_bounds (d : Data f B H) (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hz : H * z B f ≤ (1/128)^2) (hz' : offCost H C * (H * z B f) ≤ 1) :
    rows (entry f d.h) ≤ factor H C * z B f ∧
    ∃ t : V (n+1), (∀ i, t i ∈ band ∧ t i ∈ (d.D i).S.I ∧ -t i ∈ (d.D i).S.I) ∧
      (∑ i, N (delta (d.D i) (t i))^2) ≤ factor H C * z B f := by
  obtain ⟨he,hs,hv⟩ := mass_bounds d hc hf ho hz hz'
  have ht := fun i => hc.chords hf ho d.large (d.D i)
  have hi (i) : N (Diagonal.Paths.row (entry f d.h) i)^2 ≤
      2 * ((coeff H C*d.s)^2 * d.e i ^ 2) + N (d.D i).slope ^ 2 := by
    have h := row_bound (d.D i) d.large hc.large (ht i) hf ho d.tests.Large
      (d.tests.bad i) (d.tests.second i) d.tests.cont d.tests.lip (d.tests.translation i)
    have h1 := pow_le_pow_left₀ (nnn _) h 2
    linarith only [h1,sq_nonneg (coeff H C*d.s*d.e i - N (d.D i).slope / 64),
      sq_nonneg (N (d.D i).slope)]
  have hE := Diagonal.Paths.energy_nn d.e
  have ha : (10000*(coeff H C)^2+14000000)*d.s^2*Diagonal.Paths.energy d.e ≤
      factor H C * z B f := by
    unfold factor
    rw [mul_assoc _ H]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) d.sum hE (by positivity)
  have h1 := mul_nonneg (sq_nonneg (coeff H C*d.s)) hE
  have h2 := mul_nonneg (sq_nonneg d.s) hE
  constructor
  · rw [matrix_energy]
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    unfold Diagonal.Paths.energy at *
    linarith only [ha,hv,h1,h2]
  choose t ht1 ht2 ht3 ht4 using fun i => selected (d.D i) d.large (ht i) (he i)
  refine ⟨t,fun i => ⟨ht1 i,ht2 i,ht3 i⟩,(Finset.sum_le_sum fun i _ => ht4 i).trans ?_⟩
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,mul_pow]
  unfold Diagonal.Paths.energy at *
  linarith only [ha,hv,h1,h2]

end FromPaths
end Diagonal.CompactTests

