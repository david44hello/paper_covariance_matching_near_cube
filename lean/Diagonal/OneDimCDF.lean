-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimCompare
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real

namespace Projection

/-- A one-dimensional section, possibly of mass different from one. -/
structure Slice (f : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  off : ∀ x ∉ I, f x = 0
  int : Integrable f
  lc : ConcaveOn ℝ {x | 0 < f x} (fun x => log (f x))

def mass (f : ℝ → ℝ) := ∫ x, f x
def F (f : ℝ → ℝ) (x : ℝ) := ∫ y in (-1)..x, f y
def core (f : ℝ → ℝ) := interior {x | 0 < f x}

variable {f : ℝ → ℝ}

lemma Slice.mono (hf : Slice f) : Monotone (F f) := by
  intro x y hxy
  apply sub_nonneg.mp
  rw [F,F,intervalIntegral.integral_interval_sub_left hf.int.intervalIntegrable hf.int.intervalIntegrable]
  exact intervalIntegral.integral_nonneg hxy (fun t _ => hf.nn t)

lemma Slice.total (hf : Slice f) : F f 1 = mass f := by
  rw [F, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hf.off

lemma Slice.hasDeriv (hf : Slice f) {x : ℝ} (hx : x ∈ core f) :
    HasDerivAt (F f) (f x) x := by
  have hc := hf.lc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hm : ContinuousAt f x := by
    apply ContinuousAt.congr_of_eventuallyEq (Real.continuous_exp.continuousAt.comp hc)
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact (exp_log hy).symm
  exact intervalIntegral.integral_hasDerivAt_right hf.int.intervalIntegrable
    ⟨univ, univ_mem, by simpa using hf.int.aestronglyMeasurable⟩ hm

lemma Slice.between (hf : Slice f) {x y : ℝ} (h : F f x < F f y) :
    ∃ z ∈ Ioo x y, 0 < f z := by
  have hxy : x < y := lt_of_not_ge (fun hyx => h.not_ge (hf.mono hyx))
  have hp := sub_pos.mpr h
  rw [F,F,intervalIntegral.integral_interval_sub_left hf.int.intervalIntegrable hf.int.intervalIntegrable,
    intervalIntegral.integral_of_le hxy.le] at hp
  by_contra! hh
  have he : (∫ z in Ioc x y, f z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne y)] with z hz hne
    exact le_antisymm (hh z ⟨hz.1,lt_of_le_of_ne hz.2 hne⟩) (hf.nn z)
  exact hp.ne' he

lemma Slice.interior_point (hf : Slice f) {x : ℝ} (hx : 0 < F f x) (hx' : F f x < mass f) :
    x ∈ core f := by
  obtain ⟨a,ha,ha'⟩ := hf.between (x := -1) (y := x) (by simpa [F] using hx)
  obtain ⟨b,hb,hb'⟩ := hf.between (x := x) (y := 1) (by rwa [hf.total])
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Icc_mem_nhds ha.2 hb.1) (hf.lc.1.ordConnected.out ha' hb'))

lemma inverseContinuous {u v : ℝ → ℝ} {x r : ℝ}
    (hm : Monotone u) (hd : HasDerivAt u r (v x)) (hr : 0 < r)
    (he : ∀ᶠ y in 𝓝 x, u (v y) = y) : ContinuousAt v x := by
  have hx := he.self_of_nhds
  have hs := hd.tendsto_slope.eventually (lt_mem_nhds hr)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h₁ : ∀ᶠ z in 𝓝[<] v x, 0 < slope u (v x) z := hs.filter_mono (nhdsLT_le_nhdsNE _)
    have h₂ : ∀ᶠ z in 𝓝[<] v x, a < z := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha)
    obtain ⟨z,hz,haz,hzx⟩ := (h₁.and (h₂.and self_mem_nhdsWithin)).exists
    change z < v x at hzx
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hzx)] at hz
    have huz : u z < x := by linarith
    filter_upwards [he,lt_mem_nhds huz] with y hy hy'
    exact haz.trans (lt_of_not_ge fun h => (show u z < y from hy').not_ge (hy ▸ hm h))
  intro a ha
  have h₁ : ∀ᶠ z in 𝓝[>] v x, 0 < slope u (v x) z := hs.filter_mono (nhdsGT_le_nhdsNE _)
  have h₂ : ∀ᶠ z in 𝓝[>] v x, z < a := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)
  obtain ⟨z,hz,hza,hxz⟩ := (h₁.and (h₂.and self_mem_nhdsWithin)).exists
  change v x < z at hxz
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hxz)] at hz
  have huz : x < u z := by linarith
  filter_upwards [he,gt_mem_nhds huz] with y hy hy'
  exact lt_trans (lt_of_not_ge fun h => (show y < u z from hy').not_ge (hy ▸ hm h)) hza

/-- Quantiles are differentiable on (0,1) since a nontrivial log-concave
section is continuous and positive in the interior of its support. -/
lemma Slice.quantile (hf : Slice f) (hp : 0 < mass f) :
    ∃ X : ℝ → ℝ, ∀ u ∈ Ioo (0:ℝ) 1,
      X u ∈ core f ∧ X u ∈ I ∧ HasDerivAt X (mass f / f (X u)) u := by
  classical
  have hex : ∀ u : ℝ, ∃ x : ℝ, u ∈ Ioo (0:ℝ) 1 → x ∈ I ∧ F f x = u * mass f := by
    intro u
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · have h₁ : u * mass f ∈ Icc (F f (-1)) (F f 1) := by
        rw [hf.total,show F f (-1) = 0 by simp [F]]
        exact ⟨mul_nonneg hu.1.le hp.le, mul_le_of_le_one_left hp.le hu.2.le⟩
      have hc : Continuous (F f) := hf.int.continuous_primitive (-1)
      obtain ⟨x,hx,h⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn h₁
      exact ⟨x,fun _ => ⟨hx,h⟩⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose X hX using hex
  refine ⟨X,?_⟩
  intro u hu
  obtain ⟨hi,he⟩ := hX u hu
  have hc : X u ∈ core f := hf.interior_point (by rw [he]; exact mul_pos hu.1 hp)
    (by rw [he]; exact mul_lt_of_lt_one_left hp hu.2)
  refine ⟨hc,hi,?_⟩
  let G := fun y => F f y / mass f
  have hm : Monotone G := fun _ _ h => div_le_div_of_nonneg_right (hf.mono h) hp.le
  have hd : HasDerivAt G (f (X u) / mass f) (X u) := (hf.hasDeriv hc).div_const _
  have hr : 0 < f (X u) / mass f := div_pos (interior_subset hc) hp
  have hi' : ∀ᶠ y in 𝓝 u, G (X y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
    unfold G
    rw [(hX y hy).2, mul_div_cancel_right₀ _ hp.ne']
  rw [← inv_div]
  exact HasDerivAt.of_local_left_inverse (inverseContinuous hm hd hr hi') hd hr.ne' hi'

end Projection
end Diagonal.OneDim
