-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftGeometry
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

def rd (V : ℝ → ℝ) (x : ℝ) := derivWithin V (Ioi x) x

variable {I : Set ℝ} {V : ℝ → ℝ} {l r x : ℝ}

theorem rd_mono (h : ConvexOn ℝ I V) : MonotoneOn (rd V) (interior I) :=
  h.monotoneOn_rightDeriv

theorem slope_limit (h : ConvexOn ℝ I V) (hx : x ∈ interior I) :
    Tendsto (slope V x) (𝓝[>] x) (𝓝 (rd V x)) := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp
    (h.differentiableWithinAt_Ioi_of_mem_interior hx).hasDerivWithinAt
  have he : Ioi x \ {x} = Ioi x := by ext; simp
  rw [he] at hs
  exact hs

theorem right_cont (h : ConvexOn ℝ I V) (hx : x ∈ interior I) :
    ContinuousWithinAt (rd V) (Ici x) x := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_interior.mem_nhds hx)] with y hy hy'
    exact ha.trans_le (rd_mono h hx hy' hy)
  intro b hb
  obtain ⟨z,hxz,hz,hs⟩ := ((eventually_mem_nhdsWithin (s := Ioi x) (a := x)).and
    (((isOpen_interior.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
      ((slope_limit h hx).eventually (gt_mem_nhds hb)))).exists
  have hzx : x < z := hxz
  have hc : ContinuousAt (fun y => slope V y z) x := by
    simp only [slope_def_field]
    exact (continuousAt_const.sub (h.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hx))).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hzx.ne')
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hzx),
    mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hs))] with y hy hyz hy'
  exact lt_of_le_of_lt (h.rightDeriv_le_slope (interior_subset hy) (interior_subset hz)
    hyz (h.differentiableWithinAt_Ioi_of_mem_interior hy)) hy'

theorem curvature_exists (h : ConvexOn ℝ I V) (hlr : l ≤ r)
    (hsub : Icc l r ⊆ interior I) :
    ∃ g, Curvature (Ioo l r) V g := by
  let p := fun t => (projIcc l r hlr t : ℝ)
  have hmem (t) : p t ∈ Icc l r := (projIcc l r hlr t).property
  have he {t} (ht : t ∈ Ioo l r) : p t = t := by
    unfold p
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  have hm : Monotone p := by
    intro a b hab
    simp only [p,projIcc]
    gcongr
  have hc : Continuous p := continuous_subtypeVal.comp continuous_projIcc
  let F : StieltjesFunction ℝ :=
    ⟨fun t => rd V (p t), fun a b hab => rd_mono h (hsub (hmem a)) (hsub (hmem b)) (hm hab),
      fun x => (right_cont h (hsub (hmem x))).comp hc.continuousWithinAt
        (fun _ hy => hm hy)⟩
  let μ := F.measure
  refine ⟨fun x => (μ.rnDeriv volume x).toReal, h.subset
    (fun _ ht => interior_subset (hsub (Ioo_subset_Icc_self ht))) (convex_Ioo _ _),
    (μ.measurable_rnDeriv _).ennreal_toReal,μ,inferInstance,?_,Eventually.of_forall fun _ => rfl⟩
  intro a ha b hb hab
  change (F.measure (Ioc a b)).toReal = _
  rw [StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono hab))]
  change rd V (p b) - rd V (p a) = _
  rw [he hb,he ha]
  rfl

theorem enlarge {a b : ℝ} (ho : IsOpen I) (ha : a ∈ I) (hb : b ∈ I) :
    ∃ l r, l ∈ I ∧ r ∈ I ∧ l < a ∧ b < r := by
  obtain ⟨l,hl,hla⟩ := ((eventually_mem_nhdsWithin (s := Iio a) (a := a)).and
    ((ho.eventually_mem ha).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r,hr,hrb⟩ := ((eventually_mem_nhdsWithin (s := Ioi b) (a := b)).and
    ((ho.eventually_mem hb).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨l,r,hla,hrb,hl,hr⟩

end Diagonal.Paths.Lifting
