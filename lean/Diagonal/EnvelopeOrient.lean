-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBound
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
open scoped Matrix.Norms.Frobenius

variable {n k : ℕ} {b : ℝ}
abbrev Rect (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ

def project (b : ℝ) (B : Blocks n k) (R : Sq n) : Rect k n :=
  (-Real.sqrt n / b) • (B.Uᵀ * R)

def projectedMean (b : ℝ) (B : Blocks n k) (V : Rect k n) : ℝ :=
  ∫ x, cube n x * kernel16 b B.propn (Real.sqrt 3 • (V *ᵥ x))

theorem block_sum (B : Blocks n k) (y : V n) (i : Fin k) :
    (B.Uᵀ *ᵥ y) i = (Real.sqrt (B.J i).card)⁻¹ * ∑ j ∈ B.J i, y j := by
  simp [mulVec, dotProduct, Blocks.U, ite_mul, Finset.mul_sum]

theorem block_triangle (B : Blocks n k) (y : V n) :
    ∑ i, |∑ j ∈ B.J i, y j| ≤ ∑ j, |y j| := by
  calc
    _ ≤ ∑ i, ∑ j ∈ B.J i, |y j| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.biUnion B.J, |y j| :=
      (Finset.sum_biUnion fun _ _ _ _ hij => B.disjoint hij).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

theorem projected_cost (hb : 0 < b) (hn : 0 < n) (B : Blocks n k) (R : Sq n) (x : V n) :
    Real.exp (-(shifts R x) / 2) ≤
      kernel16 b B.propn (Real.sqrt 3 • (project b B R *ᵥ x)) := by
  let y := R *ᵥ x
  let z := Real.sqrt 3 • (project b B R *ᵥ x)
  have he (i : Fin k) :
      b / (2 * Real.sqrt 3) * (Real.sqrt (B.propn i) * |z i|) =
        |∑ j ∈ B.J i, y j| / 2 := by
    rcases (B.J i).eq_empty_or_nonempty with h | h
    · simp [Blocks.propn, h]
    have hpos : 0 < ((B.J i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    simp only [Blocks.propn, z, project, smul_mulVec, ← mulVec_mulVec,
      Pi.smul_apply, smul_eq_mul, block_sum, Real.sqrt_div hpos.le,
      abs_mul, abs_div, abs_neg, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hb, y]
    field_simp
  unfold kernel16
  rw [Real.exp_le_exp, neg_mul, Finset.mul_sum]
  change -(∑ j, |y j|) / 2 ≤ -∑ i, b / (2 * Real.sqrt 3) * (Real.sqrt (B.propn i) * |z i|)
  simp_rw [he, ← Finset.sum_div]
  linarith [block_triangle B y]

theorem projected_bound (hb : 0 < b) (hn : 0 < n) (B : Blocks n k) (R : Sq n) :
    shiftMean R ≤ projectedMean b B (project b B R) := by
  have hm : Continuous (project b B R).mulVec := by
    apply continuous_pi
    intro i
    simp only [mulVec, dotProduct]
    fun_prop
  exact integral_mono
    (cube_test (g := fun x => Real.exp (-shifts R x / 2)) (by fun_prop))
    (cube_test (g := fun x => kernel16 b B.propn
      (Real.sqrt 3 • (project b B R *ᵥ x))) (by fun_prop))
    (fun x => mul_le_mul_of_nonneg_left (projected_cost hb hn B R x) ((cube_isLaw _).nonneg _))

def goodRows (P : Sq n) := erase P (small P)

/-- Remaining geometric compactness for arbitrary orientations: reorient the
columns without changing occupancy, remove the large rows and diagonal, and
extract a limit for the projected perturbations. -/
def OrientationPrep (b : ℝ) : Prop :=
  ∀ (M : GaussianModel) (B : ∀ n, Blocks n M.k), ExactBlocks M B →
    ∀ (f : Laws) (T : Bases), Regime f b → Approx b f T (fun n => (B n).lift M.C) →
    ∀ (N : Dims), Goes N → ∀ (A : ∀ i, Frame (N i)),
      (∀ᶠ i in atTop, Matched (f (N i)) (A i)) →
      (∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ hit (T (N i)) (A i)) →
      ∃ (s : Dims) (A' : ∀ i, Frame (N (s i))) (W : Skew M.k), Goes s ∧
        (∀ᶠ i in atTop, hit (T (N (s i))) (A (s i)) = hit (T (N (s i))) (A' i)) ∧
        let P := fun i => perturb (T (N (s i))) (A' i)
        let V := fun i => project b (B (N (s i))) (goodRows (P i))
        Regular (N := N ∘ s) P (fun i => small (P i)) ∧
        (∃ K : ℝ, ∀ᶠ i in atTop, ‖V i‖ ≤ K) ∧
        Tendsto (fun i => V i * (B (N (s i))).U) atTop (𝓝 (M.C + W.val))

def shifted (b : ℝ) (p : V k) (A : Sq k) (z : V k) : ℝ :=
  ∫ g, kernel16 b p (A *ᵥ g + z) ∂normalVec k

/-- The independent residual in the triangular-array CLT. No comparison
between the shifted and centered Gaussian is included in this input. -/
def Regression (b : ℝ) : Prop :=
  ∀ (N : Dims), Goes N → ∀ k (B : ∀ i, Blocks (N i) k) (p : V k)
    (V : ∀ i, Rect k (N i)) (A : Sq k), (∀ j, 0 < p j) →
    (∀ i, (B i).Full) → Proportions (N := N) B p →
    (∃ K : ℝ, ∀ᶠ i in atTop, ‖V i‖ ≤ K) →
    Tendsto (fun i => V i * (B i).U) atTop (𝓝 A) →
    ∃ (s : Dims) (μ : Measure (Diagonal.V k)), Goes s ∧ IsProbabilityMeasure μ ∧
      Tendsto (fun i => projectedMean b (B (s i)) (V (s i))) atTop
        (𝓝 (∫ z, shifted b p A z ∂μ))

def ShiftMaximum (b : ℝ) : Prop :=
  ∀ k (p : V k) (A : Sq k), (∀ j, 0 < p j) → ∀ z : V k, shifted b p A z ≤ payoff b p A

theorem noise_bound (hm : ShiftMaximum b)
    (p : V k) (A : Sq k) (hp : ∀ j, 0 < p j)
    (μ : Measure (V k)) [IsProbabilityMeasure μ] :
    (∫ z, shifted b p A z ∂μ) ≤ payoff b p A := by
  calc
    _ ≤ ∫ _z, payoff b p A ∂μ := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => integral_nonneg fun _ => (kernel_pos _ _ _).le)
      (integrable_const _) (Eventually.of_forall (hm k p A hp))
    _ = _ := by simp

end Envelope
end Diagonal

