-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsNormal
public import Diagonal.CapCutsOverlap

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open scoped Matrix.Norms.Frobenius

variable (X : Cuts b M B)

/-- Even though the cut type does not impose a sign on b, its existence
already gives nonnegativity of the nominal rate parameter. -/
theorem parameter_nonneg (X : Cuts b M B) : 0 ≤ b := by
  obtain ⟨n,hv,hn⟩ := (X.tv_le.and (eventually_gt_atTop 1)).exists
  have hp : 0 < Real.sqrt n * Real.log n :=
    mul_pos (Real.sqrt_pos_of_pos (by exact_mod_cast (by omega : 0 < n)))
      (Real.log_pos (by exact_mod_cast hn))
  have h := (tv_nonneg _ _).trans hv
  rw [rate,le_div_iff₀ hp,zero_mul] at h
  linarith

theorem removed_zero {S : Set (V n)} (hs : (∫ x in S, cube n x) = 0) :
    removed S = 0 := by
  have hh := (integral_eq_zero_iff_of_nonneg (μ:=volume.restrict S)
    (cube_isLaw n).nonneg (cube_isLaw n).integrable.integrableOn).mp hs
  ext i j
  rw [removed,of_apply,Matrix.zero_apply]
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with x hx
  simp [hx]

theorem empty_cuts (hb : b = 0) :
    ∀ᶠ n in atTop, X.joint n = 0 ∧ ∀ j, X.omitted n j = 0 := by
  filter_upwards [X.mass,X.tv_le,X.bodies] with n hm ht hk
  have hr : rate b n = 0 := by simp [rate,hb]
  constructor
  · have he := le_antisymm (ht.trans_eq hr) (tv_nonneg _ _)
    rw [laws,tv_cut hk.1 (fun _ hx => hx.1)] at he
    exact removed_zero he
  intro j
  have he := hm j
  rw [hr,mul_zero] at he
  exact removed_zero he

theorem thin_all : X.Thin := by
  rcases X.parameter_nonneg.eq_or_lt with h|h
  · intro L _ j
    simp [rate,← h]
  exact X.thin h

theorem pair_overlap_all : X.PairOverlap := by
  rcases X.parameter_nonneg.eq_or_lt with h|h
  · intro j l _
    simp [rate,← h]
  exact X.pair_overlap h

theorem along_normals_all : X.AlongNormals := by
  rcases X.parameter_nonneg.eq_or_lt with h|h
  · intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [X.empty_cuts h.symm] with n hn
    simp [hn.2 j,← h]
  exact X.along_normals h

theorem moment_overlap_all : X.MomentOverlap := by
  rcases X.parameter_nonneg.eq_or_lt with h|h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [X.empty_cuts h.symm] with n hn
    simp [hn.1,hn.2]
  exact X.moment_overlap h

end Diagonal.Envelope.Cuts
