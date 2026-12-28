-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeAssembly
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Song--Zhang is needed only for quadratic polynomials. The gradient of
3 xᵀ A x is 3 (A + Aᵀ) x. All comparisons of its energy with the Frobenius
norm are carried out here. -/

def symRow (A : Mat n) (i : Fin n) : V n := fun j => A i j + A j i

def energy (f : Density n) (A : Mat n) : ℝ :=
  ∫ x, len2 (fun i => 3 * proj (symRow A i) x) * f x

/-- External analytic input. Poincaré on degree-two polynomials for a
centered log-concave density with covariance operator norm at most one,
as used after whitening and cutoff in §10. -/
def Poincare : Prop := ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {f : Density n},
    IsLaw f → Centered f → Op f 1 → ∀ A : Mat n,
      Integrable (fun x => shift A f x ^ 2 * f x) ∧
      (∫ x, shift A f x ^ 2 * f x) ≤ K * energy f A

theorem sym_rows (A : Mat n) : (∑ i, len2 (symRow A i)) ≤ 4 * frob2 A := by
  have h (i j : Fin n) : (A i j + A j i) ^ 2 ≤ 2 * A i j ^ 2 + 2 * A j i ^ 2 := by
    linarith only [sq_nonneg (A i j - A j i)]
  unfold len2 symRow
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => A j i ^ 2)]
  unfold frob2
  ring

theorem energy_bound (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (hop : Op f 1) (A : Mat n) : energy f A ≤ 36 * frob2 A := by
  unfold energy len2
  simp only [Finset.sum_mul, mul_pow, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (int_proj_sq hf hc hv (symRow A i)).const_mul (3 ^ 2)]
  simp_rw [integral_const_mul]
  rw [← Finset.mul_sum]
  have h (i : Fin n) : (∫ x, proj (symRow A i) x ^ 2 * f x) ≤ len2 (symRow A i) := by
    simpa only [one_mul] using hop (symRow A i)
  have hs := (Finset.sum_le_sum fun i _ => h i).trans (sym_rows A)
  linarith only [hs]

theorem quadratic_input (hp : Poincare) : QuadraticInput := by
  obtain ⟨K, hk, h⟩ := hp
  refine ⟨36 * K, by positivity, ?_⟩
  intro n f hf hc hv hop A
  obtain ⟨hi, hle⟩ := h hf hc hop A
  exact ⟨hi, hle.trans ((mul_le_mul_of_nonneg_left (energy_bound hf hc hv hop A) hk.le).trans_eq
    (by ring))⟩

/-- Match.EscapeBounds in §12 uses strict smallness and only the upper bounds. -/
theorem for_matching (h : Conclusion) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε →
        tv g (cube m) ≤ C * escape g ∧ G g ≤ C * escape g := by
  obtain ⟨_, _, hρ⟩ := h
  intro ρ hr hr'
  obtain ⟨C, δ, hC, hδ, h⟩ := hρ ρ hr hr'
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro m hm g hg hc hv hp he
  have h1 := h hm hg hc hv hp
  exact ⟨h1.2.1, (h1.2.2 he.le).2.2.1⟩

/-- The LocalTV hypothesis can be supplied in the conventions of Match.EvenGapLower. -/
theorem of_evenGapLower {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (h : ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → EvenLaw g →
      d g < δ → d g ≤ L * G g) : LocalTV := by
  refine ⟨L⁻¹, δ/2, by positivity, by positivity, ?_⟩
  intro m hm g hg _ he hd
  exact (inv_mul_le_iff₀ hL).mpr (h hm hg he (by linarith))

end Escape
end Diagonal
