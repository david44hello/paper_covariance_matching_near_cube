-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDim
public import Diagonal.CompactTestsPair
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

namespace FromPaths

/-- Actual normalized scalar projections supply all the hypotheses of
the quantile construction. Only the two flatness inequalities enter. -/
theorem slice_of_law {p : ℝ → ℝ} (hp : OneDim.Law p)
    (hu : ∀ y, p y ≤ 33/64) (hl : ∀ y, |y| ≤ 13/16 → 1/4 ≤ p y) :
    ∃ a : Slice, a.p = p := by
  let S := {y | 0 < p y}
  have h1 : (-(1/2):ℝ) ∈ S := lt_of_lt_of_le (by norm_num) (hl _ (by norm_num))
  have h2 : (1/2:ℝ) ∈ S := lt_of_lt_of_le (by norm_num) (hl _ (by norm_num))
  have hn : S.Nonempty := ⟨_,h1⟩
  have hs : S ⊆ Icc (-1) 1 := by
    intro x hx
    by_contra ho
    exact (show 0 < p x from hx).ne' (hp.off _ ho)
  let l := sInf S
  let r := sSup S
  have hlo : BddBelow S := ⟨-1,fun _ hx => (hs hx).1⟩
  have hhi : BddAbove S := ⟨1,fun _ hx => (hs hx).2⟩
  have hleft : -1 ≤ l := le_csInf hn (fun _ hx => (hs hx).1)
  have hright : r ≤ 1 := csSup_le hn (fun _ hx => (hs hx).2)
  have hlt : l < r := (csInf_le hlo h1).trans_lt
    (lt_of_lt_of_le (by norm_num) (le_csSup hhi h2))
  have hsub : Ioo l r ⊆ S := by
    intro x hx
    obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨b,hb,hb'⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hp.lc.1.ordConnected.out ha hb ⟨ha'.le,hb'.le⟩
  have hm : (∫ y in Ioo l r, p y) = 1 := by
    rw [← hp.mass,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne l,volume.ae_ne r] with y hyl hyr
    by_cases hy : y ∈ S
    · exact indicator_of_mem (show y ∈ Ioo l r from
        ⟨lt_of_le_of_ne (csInf_le hlo hy) hyl.symm,lt_of_le_of_ne (le_csSup hhi hy) hyr⟩) _
    have he : p y = 0 := le_antisymm (le_of_not_gt hy) (hp.nn y)
    simp [indicator,he]
  refine ⟨⟨l,r,p,hleft,hright,hlt,hp.int,hm,?_,fun _ hy => hsub hy,
    fun y _ => hu y,fun y _ => hl y,?_⟩,rfl⟩
  · intro y hy
    have hx := interior_maximal hsub isOpen_Ioo hy
    have hc := hp.lc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr_of_eventuallyEq (Real.continuous_exp.continuousAt.comp hc)
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x ht
    exact (Real.exp_log (hsub ht)).symm
  intro x hx y hy z hz hxy hyz
  let u := (z-y)/(z-x)
  let v := (y-x)/(z-x)
  have hd : 0 < z-x := by linarith
  have h₁ : 0 ≤ u := div_nonneg (by linarith) hd.le
  have h₂ : 0 ≤ v := div_nonneg (by linarith) hd.le
  have he : u + v = 1 := by unfold u v; field_simp; ring
  have hm' : u*x+v*z = y := by unfold u v; field_simp; ring
  have h := hp.lc.2 (hsub hx) (hsub hz) h₁ h₂ he
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hm'] at h
  by_contra! hbad
  have hh := lt_min_iff.mp hbad
  have h3 := Real.log_lt_log (hsub hy) hh.1
  have h4 := Real.log_lt_log (hsub hy) hh.2
  have h5 : 0 < u := div_pos (by linarith) hd
  linarith only [h,mul_lt_mul_of_pos_left h3 h5,mul_le_mul_of_nonneg_left h4.le h₂,
    congrArg (fun w => w * Real.log (p y)) he]

end FromPaths
end Diagonal.CompactTests

