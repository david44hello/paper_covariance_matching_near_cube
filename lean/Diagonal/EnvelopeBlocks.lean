-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeCutoff
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
open scoped Matrix.Norms.Frobenius
open LogConcaveEntropy278.Affine

variable {n k : ℕ} {b : ℝ}

/-- Disjoint blocks. For lower estimates the omitted coordinates are allowed. -/
structure Blocks (n k : ℕ) where
  J : Fin k → Finset (Fin n)
  disjoint : Pairwise (Function.onFun Disjoint J)

namespace Blocks
def Full (B : Blocks n k) := ∀ j, ∃ i, j ∈ B.J i
def propn (B : Blocks n k) : V k := fun i => ((B.J i).card : ℝ) / n
def U (B : Blocks n k) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun j i => if j ∈ B.J i then (Real.sqrt (B.J i).card)⁻¹ else 0
def lift (B : Blocks n k) (C : Sq k) : Sq n := B.U * C * B.Uᵀ
def retain (B : Blocks n k) (A : Sq n) : Sq n :=
  Matrix.of fun i j => if (∃ u, i ∈ B.J u) ∧ (∃ v, j ∈ B.J v) then A i j else 0

theorem orthonormal {B : Blocks n k} (hn : ∀ i, (B.J i).Nonempty) :
    B.Uᵀ * B.U = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have hp : 0 < ((B.J i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hn i)
    simp [U, ← pow_two, hp.ne']
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ B.J i
    · have hb : a ∉ B.J j := Finset.disjoint_left.mp (B.disjoint hij) ha
      simp [U, hb]
    · simp [U, ha]

theorem lifted {B : Blocks n k} (hn : ∀ i, (B.J i).Nonempty) {C : Sq k}
    (hc : C.PosSemidef) : (B.lift C).PosSemidef ∧ (B.lift C).trace = C.trace := by
  constructor
  · simpa [lift] using hc.mul_mul_conjTranspose_same B.U
  · rw [lift, trace_mul_cycle, orthonormal hn, Matrix.one_mul]

end Blocks

abbrev Dims := ℕ → ℕ
abbrev Bases := ∀ n, Frame n
abbrev Matrices := ∀ n, Sq n
abbrev Goes (N : Dims) := Tendsto N atTop atTop

def Proportions {N : Dims} (B : ∀ i, Blocks (N i) k) (q : V k) : Prop :=
  ∀ j, Tendsto (fun i => (B i).propn j) atTop (𝓝 (q j))

def Fits {N : Dims} (D : Matrices) (B : ∀ i, Blocks (N i) k) (q : V k) (C : Sq k)
    (ε : ℝ) : Prop :=
  Proportions B q ∧ 1 - ε ^ 2 ≤ ∑ i, q i ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ‖(B i).retain (D (N i)) - (B i).lift C‖ ≤ 4 * ε + δ)

def ExactBlocks (M : GaussianModel) (B : ∀ n, Blocks n M.k) : Prop :=
  (∀ n, (B n).Full) ∧ Proportions (N := id) B M.p

theorem exact_fits {M : GaussianModel} {B : ∀ n, Blocks n M.k} (h : ExactBlocks M B)
    (N : Dims) (hN : Goes N) :
    Fits (fun n => (B n).lift M.C) (N := N) (fun i => B (N i)) M.p M.C 0 := by
  refine ⟨fun j => (h.2 j).comp hN, by simp [M.total], fun δ hδ => ?_⟩
  refine Eventually.of_forall fun i => ?_
  have he : (B (N i)).retain ((B (N i)).lift M.C) = (B (N i)).lift M.C := by
    ext a b
    simp [Blocks.retain, h.1 _ a, h.1 _ b]
  rw [he, sub_self, norm_zero]
  linarith

/-- Truncate to bounded rank, group similar rows and extract converging
proportions and compressed matrices on a further subsequence. -/
def Compression : Prop :=
  ∀ (D : Matrices), (∀ᶠ n in atTop, (D n).PosSemidef ∧ (D n).trace ≤ 1) →
  ∀ N : Dims, Goes N → ∀ ε : ℝ, 0 < ε → ε < 1/2 →
    ∃ (s : Dims) (k : ℕ) (B : ∀ i, Blocks (N (s i)) k) (q : V k) (C : Sq k),
      Goes s ∧ 0 < k ∧ (∀ j, 0 < q j) ∧ ∑ j, q j ≤ 1 ∧
      C.PosSemidef ∧ C.trace ≤ 1 ∧ Fits (N := N ∘ s) D B q C ε

/-- Cube-coordinate perturbation for a frame A in coordinates set by T. -/
def perturb (T A : Frame n) : Sq n := mat T.symm * mat A - 1
def rowLen (R : Sq n) (i : Fin n) := Real.sqrt (∑ j, R i j ^ 2)
def shifts (R : Sq n) (x : V n) := ∑ i, |(R *ᵥ x) i|
def erase (P : Sq n) (I : Finset (Fin n)) : Sq n :=
  Matrix.of fun i j => if i ∈ I ∧ i ≠ j then P i j else 0
def small (P : Sq n) : Finset (Fin n) :=
  Finset.univ.filter fun i => rowLen P i ≤ (Real.sqrt (Real.sqrt n))⁻¹
def shiftMean (R : Sq n) : ℝ := ∫ x, cube n x * Real.exp (-(shifts R x) / 2)

def Regular {N : Dims} (P : ∀ i, Sq (N i)) (I : ∀ i, Finset (Fin (N i))) : Prop :=
  (∃ K : ℝ, ∀ᶠ i in atTop, ∑ j ∈ I i, rowLen (P i) j ≤ K) ∧
  (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j ∈ I i, rowLen (P i) j ≤ δ) ∧
  Tendsto (fun i => ∑ j ∈ I i, |P i j j|) atTop (𝓝 0)

/-- The crossing estimate of §14, used on all rows or as a one-sided bound
when rows have been removed. -/
def Crossings : Prop :=
  ∀ (N : Dims), Goes N → ∀ (T A : ∀ i, Frame (N i)) (I : ∀ i, Finset (Fin (N i))),
    Regular (N := N) (fun i => perturb (T i) (A i)) I →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      let a := hit (T i) (A i)
      let z := shiftMean (erase (perturb (T i) (A i)) (I i))
      a ≤ z + δ ∧ (I i = Finset.univ → z ≤ a + δ)

/-- Construct the matching rotations canceling the mixed entries on the
retained rows, with the L¹ error in the absolute shifts. -/
def Rotations (b : ℝ) : Prop :=
  ∀ (f : Laws) (T : Bases) (D : Matrices), Regime f b → Approx b f T D →
  ∀ (N : Dims), Goes N → ∀ k (B : ∀ i, Blocks (N i) k) (q : V k) (C : Sq k)
    (ε : ℝ), 0 ≤ ε → (∀ j, 0 < q j) → C.PosSemidef → C.trace ≤ 1 →
    Fits (N := N) D B q C ε → ∀ W : Skew k, ∃ A : ∀ i, Frame (N i),
      (∀ᶠ i in atTop, Matched (f (N i)) (A i)) ∧
      Regular (N := N) (fun i => perturb (T (N i)) (A i)) (fun _ => Finset.univ) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
        let R := erase (perturb (T (N i)) (A i)) Finset.univ
        let L := (-b / Real.sqrt (N i)) • (B i).lift (C + W.val)
        (∫ x, cube (N i) x * |shifts R x - shifts L x|) ≤ 10 * b * ε + δ

/-- The block central limit theorem, tested only at the needed exponential. -/
def BlockCLT (b : ℝ) : Prop :=
  ∀ (N : Dims), Goes N → ∀ k (B : ∀ i, Blocks (N i) k) (q : V k) (A : Sq k),
    (∀ j, 0 < q j) → Proportions (N := N) B q →
    Tendsto (fun i => shiftMean ((-b / Real.sqrt (N i)) • (B i).lift A))
      atTop (𝓝 (payoff b q A))

end Envelope
end Diagonal

