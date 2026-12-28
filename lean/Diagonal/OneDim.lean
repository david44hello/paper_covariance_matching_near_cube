-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimResidual
public import Diagonal.OneDimStrict
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Affinity

/-! §2, Lemma 2.1. The scalar comparison and marginal expansion include
the projection argument on all bounded cube sections. -/

theorem Support.expansion {p : ℝ → ℝ} {d s : ℝ} (h : Support p d s) :
    Nonempty (Expansion p 400000000 d) := by
  refine ⟨⟨q p s 0, s, residual p s, ?_, ?_, h.int_residual, ?_, ?_, ?_, ?_⟩⟩
  · linarith only [h.height,h.nonneg]
  · linarith only [h.tilt_sq,h.nonneg]
  · linarith only [h.mean_residual,h.nonneg]
  · intro x hx
    exact ⟨(h.range_residual x).1,(h.range_residual x).2,h.endpoint_residual x hx⟩
  · exact fun x _ => Support.formula p s x
  exact fun σ _ hσ => h.toLaw.levels σ hσ

theorem Law.expansion {p : ℝ → ℝ} {d : ℝ} (h : Law p) (hd : d ≤ 1 / 10^16)
    (hb : 1 - 3 * (∫ x, x^2 * p x) + 4 * (∫ x, x * p x)^2 ≤ d) :
    Nonempty (Expansion p 400000000 d) := by
  obtain ⟨_,hs⟩ := h.support hd hb
  exact hs.expansion

theorem Support.bounds {p : ℝ → ℝ} {d s : ℝ} (h : Support p d s) :
    |q p s 0| + s^2 + (∫ x, line x * residual p s x) ≤ 400000000*d ∧
    ∀ x, |x| < 1 → 0 ≤ residual p s x ∧
      residual p s x ≤ min 1 (400000000*d / (1-|x|)) := by
  constructor
  · linarith only [h.height,h.tilt_sq,h.mean_residual,h.nonneg]
  intro x hx
  exact ⟨(h.range_residual x).1,le_min (h.range_residual x).2
    ((le_div_iff₀ (sub_pos.mpr hx)).mpr (h.endpoint_residual x hx))⟩

theorem marginal_support {B : ℝ} (hB : 4 ≤ B) {n : ℕ} {f : Density (n+1)}
    (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (hi : zi B f i ≤ 1 / 10^16) :
    ∃ s, Support (marginal f i) (zi B f i) s := by
  apply (marginal_law_cube hf ho i).support hi
  rw [marginal_mean hf ho i, marginal_moment hf ho i, zi_eq hf ho B i, second]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (sq_nonneg _))

theorem marginalExpansion {B : ℝ} (hB : 4 ≤ B) : MarginalExpansion B := by
  refine ⟨400000000,1 / 10^16,by norm_num,by norm_num,?_⟩
  intro n f hf ho i hi
  obtain ⟨s,hs⟩ := marginal_support hB hf ho i hi
  exact hs.expansion

theorem lemma21 :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ Affinity.Scalar κ ∧
      ∀ B : ℝ, 4 ≤ B → MarginalExpansion B :=
  ⟨1,one_pos,le_rfl,scalar,fun _ hB => marginalExpansion hB⟩

end Diagonal.OneDim
