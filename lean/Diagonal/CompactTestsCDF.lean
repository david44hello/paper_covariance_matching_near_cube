-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsQuantile
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


/-- A scalar slice, with the open support and the concrete flatness bounds
from §2. The density is normalized relative to Lebesgue measure. -/
structure Slice where
  l : ℝ
  r : ℝ
  p : ℝ → ℝ
  left : -1 ≤ l
  right : r ≤ 1
  lr : l < r
  int : Integrable p
  mass : (∫ y in Ioo l r, p y) = 1
  pc : ContinuousOn p (Ioo l r)
  pos : ∀ y ∈ Ioo l r, 0 < p y
  upper : ∀ y ∈ Ioo l r, p y ≤ 33/64
  lower : ∀ y ∈ Ioo l r, |y| ≤ 13/16 → 1/4 ≤ p y
  unimodal : ∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r, ∀ z ∈ Ioo l r,
    x < y → y < z → min (p x) (p z) ≤ p y

namespace Slice

variable (a : Slice)

def F (x : ℝ) := ∫ y in a.l..x, a.p y

theorem left_F : a.F a.l = 0 := by simp [F]
theorem right_F : a.F a.r = 1 := by
  rw [F, intervalIntegral.integral_of_le a.lr.le, integral_Ioc_eq_integral_Ioo,a.mass]

theorem F_cont : Continuous a.F := a.int.continuous_primitive _

theorem F_deriv {x : ℝ} (hx : x ∈ Ioo a.l a.r) : HasDerivAt a.F (a.p x) x :=
  intervalIntegral.integral_hasDerivAt_right a.int.intervalIntegrable
    (a.pc.stronglyMeasurableAtFilter isOpen_Ioo _ hx)
    (a.pc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem F_mono : StrictMonoOn a.F (Icc a.l a.r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) a.F_cont.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(a.F_deriv hx).deriv]
  exact a.pos x hx

theorem F_surj : SurjOn a.F (Icc a.l a.r) (Icc 0 1) := by
  have h := (a.F_cont.continuousOn (s := Icc a.l a.r)).surjOn_Icc
    (left_mem_Icc.mpr a.lr.le) (right_mem_Icc.mpr a.lr.le)
  rwa [left_F,right_F] at h

def q := Function.invFunOn a.F (Icc a.l a.r)

theorem q_spec {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    a.q s ∈ Icc a.l a.r ∧ a.F (a.q s) = s :=
  ⟨Function.invFunOn_pos (a.F_surj hs) |>.1, Function.invFunOn_pos (a.F_surj hs) |>.2⟩

theorem q_cont : ContinuousOn a.q (Icc 0 1) := by
  let f : Icc a.l a.r → Icc (0:ℝ) 1 := fun x => ⟨a.F x, by
    have h1 := a.F_mono.monotoneOn (left_mem_Icc.mpr a.lr.le) x.property x.property.1
    have h2 := a.F_mono.monotoneOn x.property (right_mem_Icc.mpr a.lr.le) x.property.2
    rw [a.left_F] at h1
    rw [a.right_F] at h2
    exact ⟨h1,h2⟩⟩
  let e : Icc a.l a.r ≃ Icc (0:ℝ) 1 :=
    ⟨f,fun y => ⟨a.q y,(a.q_spec y.property).1⟩,
     fun x => Subtype.ext (a.F_mono.injOn (a.q_spec (f x).property).1 x.property
        (a.q_spec (f x).property).2),
     fun y => Subtype.ext (a.q_spec y.property).2⟩
  have hc : Continuous e := (a.F_cont.comp continuous_subtypeVal).subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp hc.homeoOfEquivCompactToT2.symm.continuous

theorem q_mem {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : a.q s ∈ Ioo a.l a.r := by
  obtain ⟨h,e⟩ := a.q_spec (Ioo_subset_Icc_self hs)
  refine ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩
  · intro he
    rw [← he,a.left_F] at e
    exact hs.1.ne e
  · intro he
    rw [he,a.right_F] at e
    exact hs.2.ne' e

def v (s : ℝ) := (a.p (a.q s))⁻¹

theorem v_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < a.v s :=
  inv_pos.mpr (a.pos _ (a.q_mem hs))

theorem q_deriv {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt a.q (a.v s) s := by
  refine HasDerivAt.of_local_left_inverse (a.q_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    (a.F_deriv (a.q_mem hs)) (a.pos _ (a.q_mem hs)).ne' ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
  exact (a.q_spec hu).2

theorem v_cont : ContinuousOn a.v (Ioo 0 1) :=
  (a.pc.comp (a.q_cont.mono Ioo_subset_Icc_self)
    (fun _ hs => a.q_mem hs)).inv₀ (fun _ hs => (a.pos _ (a.q_mem hs)).ne')

theorem q_image : a.q '' Ioo 0 1 = Ioo a.l a.r := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact a.q_mem hs
  intro hx
  have h : a.F x ∈ Ioo (0:ℝ) 1 := by
    have hl := a.F_mono (left_mem_Icc.mpr a.lr.le) (Ioo_subset_Icc_self hx) hx.1
    have hr := a.F_mono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr a.lr.le) hx.2
    rw [left_F] at hl
    rw [right_F] at hr
    exact ⟨hl,hr⟩
  have he := a.q_spec (Ioo_subset_Icc_self h)
  exact ⟨a.F x,h,a.F_mono.injOn he.1 (Ioo_subset_Icc_self hx) he.2⟩

def mean := ∫ y in Ioo a.l a.r, y * a.p y

theorem q_mean : (∫ s in Ioo (0:ℝ) 1, a.q s) = a.mean := by
  have hmono := monotone_quad (p := a.v) a.q_cont (fun _ hs => a.q_deriv hs)
    (fun _ hs => a.v_pos hs)
  rw [mean,← a.q_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hs => (a.q_deriv hs).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [smul_eq_mul,abs_of_pos (a.v_pos hs),v,mul_left_comm, inv_mul_cancel₀
    (a.pos _ (a.q_mem hs)).ne',mul_one]

theorem tails {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    s = (∫ x in Ioo a.l (a.q s), a.p x) ∧
    1-s = (∫ x in Ioo (a.q s) a.r, a.p x) := by
  have he := (a.q_spec (Ioo_subset_Icc_self hs)).2
  have hx := a.q_mem hs
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (a.int.intervalIntegrable (a := a.l) (b := a.q s))
    (a.int.intervalIntegrable (a := a.q s) (b := a.r))
  rw [show (∫ x in a.l..a.r, a.p x) = 1 from a.right_F,
    show (∫ x in a.l..a.q s, a.p x) = s from he,
    intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo] at ht
  rw [F,intervalIntegral.integral_of_le hx.1.le,integral_Ioc_eq_integral_Ioo] at he
  exact ⟨he.symm,by linarith⟩

theorem bound {x y c : ℝ} (hxy : x ≤ y) (h : ∀ u ∈ Ioo x y, a.p u ≤ c) :
    (∫ u in Ioo x y, a.p u) ≤ (y-x)*c := by
  have he := setIntegral_mono_on a.int.integrableOn (int_const c) measurableSet_Ioo h
  rwa [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hxy)] at he

theorem tail {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : weight s * a.v s ≤ 2 := by
  have hx := a.q_mem hs
  have hpos := a.pos _ hx
  have ht := a.tails hs
  rw [v,← div_eq_mul_inv,div_le_iff₀ hpos]
  by_cases h : ∀ u ∈ Ioo a.l (a.q s), a.p u ≤ a.p (a.q s)
  · refine (min_le_left _ _).trans ?_
    refine ht.1.le.trans ?_
    exact (a.bound hx.1.le h).trans (mul_le_mul_of_nonneg_right
      (by linarith [a.left,hx.2,a.right]) hpos.le)
  push Not at h
  obtain ⟨x,hx',hp⟩ := h
  refine (min_le_right _ _).trans ?_
  rw [ht.2]
  refine (a.bound hx.2.le ?_).trans (mul_le_mul_of_nonneg_right
    (by linarith [a.left,hx.1,a.right]) hpos.le)
  intro z hz
  have hh := a.unimodal x ⟨hx'.1,hx'.2.trans hx.2⟩ _ hx z ⟨hx.1.trans hz.1,hz.2⟩ hx'.2 hz.1
  exact (min_le_iff.mp hh).resolve_left (not_le.mpr hp)

theorem flat {s : ℝ} (hs : s ∈ Icc (1/8:ℝ) (7/8)) :
    |a.q s - (2*s-1)| ≤ 1/16 ∧ a.v s ≤ 4 := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hx := a.q_mem hs'
  have ht := a.tails hs'
  have h1 := a.bound hx.1.le (fun u hu => a.upper u ⟨hu.1,hu.2.trans hx.2⟩)
  have h2 := a.bound hx.2.le (fun u hu => a.upper u ⟨hx.1.trans hu.1,hu.2⟩)
  have hd : |a.q s - (2*s-1)| ≤ 1/16 := by
    rw [abs_le]
    constructor <;> linarith [a.left,a.right,hs'.1,hs'.2]
  refine ⟨hd,?_⟩
  have hl := a.lower _ hx (by rw [abs_le] at hd ⊢; constructor <;> linarith [hs.1,hs.2])
  rw [v,inv_le_iff_one_le_mul₀ (a.pos _ hx)]
  linarith

def path : Path :=
  ⟨a.q,a.v,a.q_cont,fun _ hs => a.q_deriv hs,fun _ hs => a.v_pos hs,
    a.v_cont,fun _ hs => a.tail hs,fun _ hs => a.flat hs⟩

end Slice
end Diagonal.CompactTests

