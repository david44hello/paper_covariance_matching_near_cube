-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelTail
public import Diagonal.ParallelMoment
public import Diagonal.ParallelScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

/-- The hypotheses on the standardized limiting pair. Uniformity of the
second coordinate includes its zero mean and variance 1/3. -/
structure Standard (P : Prob) : Prop where
  lc : LogConcave P
  unif : Uniform P
  int : Integrable Prod.fst (M P)
  centered : (∫ x, x.1 ∂M P) = 0
  variance : (∫ x, x.1 ^ 2 ∂M P) = 1
  int_cross : Integrable (fun x => x.1*x.2) (M P)
  cross : (∫ x, x.1*x.2 ∂M P) = 0

variable {D : ℕ → Data} {P : Prob}

lemma standard_limit (h : Failure D) (ht : Tendsto (fun n => (D n).prob) atTop (𝓝 P)) :
    Standard P := by
  have h₁ := weak_moment ht continuous_fst (B := 1) (a := 0)
    (fun n => (D n).test continuous_fst) (fun n => (D n).test (by fun_prop))
    (fun n => (D n).variance.le) (fun n => (D n).mean_zero)
  have h₂ := weak_moment ht (g := fun x => x.1 ^ 2) (by fun_prop)
    (B := 325 * 40^4) (a := 1) (fun n => (D n).test (by fun_prop))
    (fun n => (D n).test (by fun_prop))
    (fun n => by simpa only [← pow_mul] using (D n).fourth)
    (fun n => (D n).variance)
  have h₃ := weak_moment ht (g := fun x => x.1*x.2) (by fun_prop) (B := 1) (a := 0)
    (fun n => (D n).test (by fun_prop)) (fun n => (D n).test (by fun_prop))
    (by
      intro n
      rw [← (D n).variance]
      apply integral_mono_ae ((D n).test (by fun_prop)) ((D n).test (by fun_prop))
      obtain ⟨_,hb⟩ := (D n).bounded
      filter_upwards [hb] with x hx
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx.2))
    (fun n => (D n).orthogonal)
  exact ⟨lc_limit ht (fun n => (D n).chords),uniform_limit h ht,h₁.1,h₁.2,h₂.2,h₃.1,h₃.2⟩

end Diagonal.Parallel
