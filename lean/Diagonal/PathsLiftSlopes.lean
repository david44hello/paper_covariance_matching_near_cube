-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftStieltjes
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}
variable {I J : Set ℝ} {Ik : ℕ → Set ℝ} {V : ℝ → ℝ} {U : ℕ → ℝ → ℝ}

theorem secant_convergence (h : ∀ t ∈ J, Tendsto (fun k => U k t) atTop (𝓝 (V t)))
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    Tendsto (fun k => slope (U k) x y) atTop (𝓝 (slope V x y)) := by
  simp only [slope_def_field]
  exact ((h _ hy).sub (h _ hx)).div_const _

theorem rd_convergence (hJ : IsOpen J) (hI : J ⊆ I) (hIk : ∀ k, J ⊆ Ik k)
    (hv : ConvexOn ℝ I V) (hu : ∀ k, ConvexOn ℝ (Ik k) (U k))
    (h : ∀ t ∈ J, Tendsto (fun k => U k t) atTop (𝓝 (V t)))
    {x : ℝ} (hx : x ∈ J) (hc : ContinuousWithinAt (rd V) (interior I) x) :
    Tendsto (fun k => rd (U k) x) atTop (𝓝 (rd V x)) := by
  have hi : J ⊆ interior I := interior_maximal hI hJ
  have hk (k) : x ∈ interior (Ik k) := interior_maximal (hIk k) hJ hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hcx : ContinuousAt (rd V) x :=
      hc.continuousAt (isOpen_interior.mem_nhds (hi hx))
    obtain ⟨z,hzx,hz,hd⟩ := ((eventually_mem_nhdsWithin (s := Iio x) (a := x)).and
      (((hJ.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
        ((hcx.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds))).exists
    have hs := hd.trans_le (hv.rightDeriv_le_slope (hI hz) (hI hx) hzx
      (hv.differentiableWithinAt_Ioi_of_mem_interior (hi hz)))
    filter_upwards [(secant_convergence h hz hx).eventually (lt_mem_nhds hs)] with k hk'
    exact hk'.trans_le (((hu k).slope_le_leftDeriv (hIk k hz) (hIk k hx) hzx
      ((hu k).differentiableWithinAt_Iio_of_mem_interior (hk k))).trans
        ((hu k).leftDeriv_le_rightDeriv_of_mem_interior (hk k)))
  intro b hb
  obtain ⟨z,hxz,hz,hd⟩ := ((eventually_mem_nhdsWithin (s := Ioi x) (a := x)).and
    (((hJ.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
      ((slope_limit hv (hi hx)).eventually (gt_mem_nhds hb)))).exists
  filter_upwards [(secant_convergence h hx hz).eventually (gt_mem_nhds hd)] with k hk'
  exact lt_of_le_of_lt ((hu k).rightDeriv_le_slope (hIk k hx) (hIk k hz) hxz
    ((hu k).differentiableWithinAt_Ioi_of_mem_interior (hk k))) hk'

/-- Outside a countable set one can pass to the right derivative at
both ends of any interior interval, hence to its Stieltjes mass. -/
theorem interval_convergence (hJ : IsOpen J) (hI : J ⊆ I) (hIk : ∀ k, J ⊆ Ik k)
    (hv : ConvexOn ℝ I V) (hu : ∀ k, ConvexOn ℝ (Ik k) (U k))
    (h : ∀ t ∈ J, Tendsto (fun k => U k t) atTop (𝓝 (V t)))
    {μ : Measure ℝ} {ν : ℕ → Measure ℝ}
    (hm : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → μ.real (Ioc a b) = rd V b - rd V a)
    (hn : ∀ k, ∀ a ∈ Ik k, ∀ b ∈ Ik k, a ≤ b → (ν k).real (Ioc a b) = rd (U k) b - rd (U k) a) :
    ∃ T : Set ℝ, Dense T ∧ ∀ a ∈ J, a ∈ T → ∀ b ∈ J, b ∈ T → a ≤ b →
      Tendsto (fun k => (ν k).real (Ioc a b)) atTop (𝓝 (μ.real (Ioc a b))) := by
  let T := {x | x ∈ interior I ∧ ¬ ContinuousWithinAt (rd V) (interior I) x}ᶜ
  have hT : Dense T := ((rd_mono hv).countable_not_continuousWithinAt).dense_compl ℝ
  have he {x} (hx : x ∈ J) (ht : x ∈ T) :=
    rd_convergence hJ hI hIk hv hu h hx (Classical.byContradiction fun h' =>
      ht ⟨interior_maximal hI hJ hx,h'⟩)
  refine ⟨T,hT,?_⟩
  intro a ha ha' b hb hb' hab
  rw [hm _ (hI ha) _ (hI hb) hab]
  exact ((he hb hb').sub (he ha ha')).congr' (Eventually.of_forall fun k =>
    (hn k _ (hIk k ha) _ (hIk k hb) hab).symm)

end Diagonal.Paths.Lifting
