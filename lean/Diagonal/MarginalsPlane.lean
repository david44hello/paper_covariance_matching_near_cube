-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MarginalsPush
public import Diagonal.Escape
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals
open Escape
open Affinity (sectionAt marginal)
variable {n : ℕ}

def pair (i : Fin (n+2)) (j : Fin (n+1)) (p : V 2 × V n) : V (n+2) :=
  insert i (p.1 0, insert j (p.1 1,p.2))

theorem pair_chart (i : Fin (n+2)) (j : Fin (n+1)) : Chart (pair i j) := by
  constructor
  · have hi := (insert_chart i).cont
    have hj := (insert_chart j).cont
    exact hi.comp (((continuous_apply 0).comp continuous_fst).prodMk
      (hj.comp (((continuous_apply 1).comp continuous_fst).prodMk continuous_snd)))
  · exact fun x z => ((insert_chart j).dom (x 1) z).trans ((insert_chart i).dom (x 0) _)
  intro p q a b
  change insert i (a * p.1 0 + b * q.1 0,insert j
    (a * p.1 1 + b * q.1 1,a • p.2 + b • q.2)) = _
  have hj : insert j (a * p.1 1 + b * q.1 1,a • p.2 + b • q.2) =
      a • insert j (p.1 1,p.2) + b • insert j (q.1 1,q.2) :=
    (insert_chart j).lin (p.1 1,p.2) (q.1 1,q.2) a b
  rw [hj]
  exact (insert_chart i).lin (p.1 0,insert j (p.1 1,p.2)) (q.1 0,insert j (q.1 1,q.2)) a b

theorem pair_measure (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurePreserving (pair i j) (volume.prod volume) volume :=
  (insert_measure i).comp (((MeasurePreserving.id (volume : Measure ℝ)).prod
    (insert_measure j)).comp (volume_preserving_prodAssoc.comp
      ((volume_preserving_piFinTwo (fun _ => ℝ)).prod (MeasurePreserving.id (volume : Measure (V n))))))

/-- The free coordinates agree in the two insertion orders, including
the case of a zero-dimensional free space. -/
theorem swap (i : Fin (n+2)) (j : Fin (n+1)) (x y : ℝ) (z : V n) :
    pair i j (![x,y],z) = pair (i.succAbove j) (j.predAbove i) (![y,x],z) := by
  ext k
  revert k
  rw [i.forall_iff_succAbove,j.forall_iff_succAbove]
  constructor
  · have h := Fin.succAbove_succAbove_predAbove i j
    refine Eq.trans ?_ (congrArg (pair (i.succAbove j) (j.predAbove i) (![y,x],z)) h)
    simp [pair,insert]
  constructor
  · simp [pair,insert]
  intro k
  have h := Fin.succAbove_succAbove_succAbove_predAbove i j k
  refine Eq.trans ?_ (congrArg (pair (i.succAbove j) (j.predAbove i) (![y,x],z)) h)
  simp [pair,insert]

variable {F : Density (n+2)}

theorem row (hf : IsLaw F) (i : Fin (n+2)) (j : Fin (n+1)) (x : ℝ) :
    Integrable (fun y => profile F (pair i j) ![x,y]) ∧
      (∫ y, profile F (pair i j) ![x,y]) = marginal F i x :=
  ⟨((Affinity.split_integrable_iff _ j).mpr (coord_int hf i x)).integral_prod_left,
    (Affinity.integrate_split (coord_int hf i x) j).symm⟩

theorem col (hf : IsLaw F) (i : Fin (n+2)) (j : Fin (n+1)) (y : ℝ) :
    Integrable (fun x => profile F (pair i j) ![x,y]) ∧
      (∫ x, profile F (pair i j) ![x,y]) = marginal F (i.succAbove j) y := by
  have he (x : ℝ) : profile F (pair i j) ![x,y] =
      profile F (pair (i.succAbove j) (j.predAbove i)) ![y,x] :=
    integral_congr_ae (.of_forall fun z => congrArg F (swap i j x y z))
  simp_rw [he]
  exact row hf _ _ y

theorem window {f : Density (n+1)} (hi : Integrable f) (i : Fin (n+1)) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (∫ z in {z | z i ∈ s}, f z) = ∫ t in s, marginal f i t := by
  have hm : MeasurableSet {z : V (n+1) | z i ∈ s} := hs.preimage (measurable_pi_apply i)
  rw [← integral_indicator hm, Affinity.integrate_split (hi.indicator hm) i,
    ← integral_indicator hs]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ s <;> simp [marginal,sectionAt,indicator,ht]

theorem rectangles (hf : IsLaw F) (i : Fin (n+2)) (j : Fin (n+1))
    (a b : Set ℝ) (ha : MeasurableSet a) (hb : MeasurableSet b) :
    (∫ z in {z | z i ∈ a} ∩ {z | z (i.succAbove j) ∈ b}, F z) =
      ∫ x in a, ∫ y in b, profile F (pair i j) ![x,y] := by
  let s := {z : V (n+2) | z (i.succAbove j) ∈ b}
  have hs : MeasurableSet s := hb.preimage (measurable_pi_apply _)
  rw [← setIntegral_indicator hs,window (hf.integrable.indicator hs) i ha]
  apply setIntegral_congr_fun ha
  intro x _
  refine Eq.trans ?_ (window (coord_int hf i x) j hb)
  rw [← integral_indicator (show MeasurableSet {y : V (n+1) | y j ∈ b} from
    hb.preimage (measurable_pi_apply j))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h : (i.insertNth x y : V (n+2)) ∈ s ↔ y j ∈ b := by
    change (i.insertNth x y : V (n+2)) (i.succAbove j) ∈ b ↔ _
    rw [Fin.insertNth_apply_succAbove]
  by_cases hy : y j ∈ b
  · rw [sectionAt,indicator_of_mem (h.mpr hy),indicator_of_mem (show y ∈ {y | y j ∈ b} from hy)]
    rfl
  rw [sectionAt,indicator_of_notMem (mt h.mp hy),
    indicator_of_notMem (show y ∉ {y | y j ∈ b} from hy)]

theorem plane (hf : IsLaw F) (i : Fin (n+2)) (j : Fin (n+1)) :
    PlaneMarginal F i (i.succAbove j) (marginal F i) (marginal F (i.succAbove j))
      (profile F (pair i j)) := by
  refine ⟨(pair_chart i j).law hf (pair_measure i j),?_,row hf i j,col hf i j,rectangles hf i j⟩
  apply (pair_chart i j).push hf (pair_measure i j)
    (P := fun z => z ∘ ![i,i.succAbove j])
  · exact measurable_pi_iff.mpr fun k => measurable_pi_apply _
  intro x z
  ext k
  fin_cases k <;> simp [pair,insert]

end Diagonal.Marginals
