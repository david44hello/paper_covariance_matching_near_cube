-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OmittedLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition
open Match Match.Potential
variable {n k : ℕ} {f : Density n}

/-- A concentric subcube has nonpositive integral of each coordinate
score. The formula covers a null section as well. -/
theorem box_score {r c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 0 ≤ c) (i : Fin k) :
    (∫ y : V k, (3 * (y i * y i) - 1) *
      (Box.box k r).indicator (fun _ => c) y) ≤ 0 := by
  let B := Box.box k r
  have hb : IsClosed B := by
    simp only [B,Box.box,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  have hb' : IsCompact B := (Q_body k).1.of_isClosed_subset hb (fun _ hx j => (hx j).trans hr')
  let u := B.indicator (fun _ => c)
  have hi : Integrable u := (integrable_indicator_iff hb.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hb')
  have hj : Integrable (fun y => y i * y i * u y) := by
    have h : Continuous (fun y : V k => y i * y i * c) := by fun_prop
    have ht : IntegrableOn (fun y : V k => y i * y i * c) B :=
      h.continuousOn.integrableOn_compact hb'
    refine ((integrable_indicator_iff hb.measurableSet).mpr ht).congr ?_
    filter_upwards with y
    by_cases hy : y ∈ B <;> simp [u,hy]
  simp only [sub_mul,one_mul,mul_assoc (3:ℝ)]
  rw [integral_sub (hj.const_mul 3) hi,integral_const_mul,Box.box_second,Box.box_mass,
    ite_eq_left rfl,max_eq_left hr]
  have hh := mul_le_mul_of_nonneg_right (show r^2 ≤ 1 by nlinarith)
    (show 0 ≤ (2*r)^k*c by positivity)
  linarith only [hh]

theorem retained_vertical (P : Potential f) (hk : 0 < k) (hm : 0 < P.mass k) (i : Fin k) :
    score (Q (n+k) ∩ P.lift k) (Fin.natAdd n i) (Fin.natAdd n i) ≤ 0 := by
  let S := Q (n+k) ∩ P.lift k
  let c := ((2:ℝ)^(n+k))⁻¹
  let F : Density (n+k) := fun z => (3 * (z (Fin.natAdd n i) * z (Fin.natAdd n i)) - 1) * c
  have hs : IsCompact S := (Q_body _).1.inter_right (P.lift_closed hk hm)
  have hi : Integrable (S.indicator F) := (integrable_indicator_iff hs.measurableSet).mpr
    ((show Continuous F by unfold F; fun_prop).continuousOn.integrableOn_compact hs)
  rw [score,Matrix.of_apply,Matrix.one_apply_eq]
  change (∫ z in S, F z) ≤ 0
  rw [← integral_indicator hs.measurableSet, split_integral (n := n) (k := k) hi]
  refine integral_nonpos fun x => ?_
  by_cases hx : x ∈ Q n ∧ P.base k x
  · let r := min 1 (P.height k x / P.r k)
    have hr : 0 ≤ r := le_min zero_le_one (div_nonneg (P.height_nonneg k x) (P.r_pos hm).le)
    have he (y : V k) : joinV n k (x,y) ∈ S ↔ y ∈ Box.box k r := by
      simp only [S,mem_inter_iff,join_cube,join_mem,hx.1,hx.2,true_and]
      exact ⟨fun h j => le_min (h.1 j) (h.2 j),fun h =>
        ⟨fun j => (h j).trans (min_le_left _ _),fun j => (h j).trans (min_le_right _ _)⟩⟩
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (box_score hr (min_le_left _ _) (show 0 ≤ c by unfold c; positivity) i)
    filter_upwards with y
    by_cases hy : y ∈ Box.box k r <;> simp [he, F, hy]
  · have he (y : V k) : joinV n k (x,y) ∉ S := fun h =>
      hx ⟨((join_cube _ _).mp h.1).1,((P.join_mem x y).mp h.2).1⟩
    simp [he]

theorem missing_vertical (P : Potential f) (hk : 0 < k) (hm : 0 < P.mass k) (i : Fin k) :
    0 ≤ score (Q (n+k) \ P.lift k) (Fin.natAdd n i) (Fin.natAdd n i) := by
  let j := Fin.natAdd n i
  let g := fun z : V (n+k) => testEntry j j z * ((2:ℝ)^(n+k))⁻¹
  have hs : IntegrableOn g (Q (n+k)) := (show Continuous g by unfold g testEntry; fun_prop).continuousOn.integrableOn_compact
    (Q_body _).1
  have he := integral_inter_add_sdiff (P.lift_closed hk hm).measurableSet hs
  have hq : score (Q (n+k)) = 0 := by rw [score_diff (Q_body _),sub_self]
  have hz : (∫ z in Q (n+k), g z) = 0 := congrArg (fun M : Mat (n+k) => M j j) hq
  have hl : (∫ z in Q (n+k) ∩ P.lift k, g z) ≤ 0 := retained_vertical P hk hm i
  change 0 ≤ ∫ z in Q (n+k) \ P.lift k, g z
  linarith only [he,hz,hl]

theorem trace_top_le (M : Mat (n+k)) (h : ∀ i : Fin k, 0 ≤ M (Fin.natAdd n i) (Fin.natAdd n i)) :
    (topBlock (n := n) M).trace ≤ M.trace := by
  rw [Matrix.trace, Matrix.trace, Fin.sum_univ_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => h i))

end Diagonal.Transition
