-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimPrekopa
public import Diagonal.AffinityScalar
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Affinity
variable {n : ℕ} {f : Density (n+1)}

lemma marginal_moment (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (k : ℕ) :
    (∫ x, x^k * marginal f i x) = ∫ y, y i ^ k * f y := by
  rw [integrate_split (moment_int hf ho i k) i]
  simp only [marginal, sectionAt, Fin.insertNth_apply_same, integral_const_mul]

lemma marginal_mean (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) :
    (∫ x, x * marginal f i x) = mean f i := by
  simpa [mean] using marginal_moment hf ho i 1

theorem scalar : Affinity.Scalar 1 := by
  intro m f hf ho i
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := (marginal_law_cube hf ho i).variance
    rw [marginal_mean hf ho i,marginal_moment hf ho i] at h
    have he := zi_eq hf ho 3 i
    unfold zi second at he
    linarith only [he,h]

theorem exists_scalar : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ Affinity.Scalar κ :=
  ⟨1, one_pos, le_rfl, scalar⟩

end Diagonal.OneDim
