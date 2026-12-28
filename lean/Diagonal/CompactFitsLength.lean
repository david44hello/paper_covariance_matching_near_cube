-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsShape
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {V g : ℝ → ℝ} {I : Set ℝ} {a b l r : ℝ}

/-- On an extendible segment the squared curvature length is bounded
by twice the height at each of the extended endpoints. -/
theorem local_sq (p : Shape V d δ) (h : ConvexOn ℝ unit V)
    (hg : Curvature I V g) (ha : a ∈ I) (hb : b ∈ I)
    (hl : l ∈ unit) (hr : r ∈ unit) (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (h1 : b-a ≤ 2*(a-l)) (h2 : b-a ≤ 2*(r-b)) :
    pathLength a b g ^ 2 ≤ 2 * (p.U l + p.U r) := by
  have ha' : a ∈ unit := ⟨hl.1.trans hla,hab.trans_lt (hbr.trans hr.2)⟩
  have hb' : b ∈ unit := ⟨ha'.1.trans_le hab,hbr.trans hr.2⟩
  have ha0 : a ∈ interior unit := by rw [isOpen_Ioo.interior_eq]; exact ha'
  have hb0 : b ∈ interior unit := by rw [isOpen_Ioo.interior_eq]; exact hb'
  have hh := h.slope_le_leftDeriv hl ha' hla
    (h.differentiableWithinAt_Iio_of_mem_interior ha0)
  have hu := hh.trans (h.leftDeriv_le_rightDeriv_of_mem_interior ha0)
  have hv := h.rightDeriv_le_slope hb' hr hbr
    (h.differentiableWithinAt_Ioi_of_mem_interior hb0)
  rw [slope_def_field] at hu hv
  have hs : -p.c-p.U l/(a-l) ≤ derivWithin V (Ioi a) a := by
    refine le_trans ?_ hu
    rw [le_div_iff₀ (sub_pos.mpr hla),sub_mul,div_mul_cancel₀ _ (by linarith)]
    linarith only [(p.sides l hl).2,(p.sides a ha').1]
  have ht : derivWithin V (Ioi b) b ≤ -p.c+p.U r/(r-b) := by
    refine hv.trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hbr),add_mul,div_mul_cancel₀ _ (by linarith)]
    linarith only [(p.sides r hr).2,(p.sides b hb').1]
  obtain ⟨hi,hj,hk⟩ := ac_mass hg ha hb hab
  have hlen : pathLength a b g ^ 2 ≤
      (b-a)*(derivWithin V (Ioi b) b - derivWithin V (Ioi a) a) := by
    rcases hab.eq_or_lt with e|e
    · simp only [pathLength,e,integral_Icc_eq_integral_Ioc,Ioc_self,setIntegral_empty]
      simp
    have hm : (volume.restrict (Icc a b)).real univ = b-a := by
      simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have he := cell_cauchy (by rw [hm]; linarith : 0 < (volume.restrict (Icc a b)).real univ)
      hi hj hk
    rw [hm] at he
    refine (pow_le_pow_left₀ (integral_nonneg (speed_nonneg _)) he 2).trans_eq
      (Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hab)
        ((integral_nonneg (fun x => sq_nonneg (speed g x))).trans hk)))
  have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg (p.nn l) (sub_nonneg.mpr hla.le))
  have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg (p.nn r) (sub_nonneg.mpr hbr.le))
  rw [mul_left_comm _ 2,div_mul_cancel₀ _ (sub_pos.mpr hla).ne'] at h3
  rw [mul_left_comm _ 2,div_mul_cancel₀ _ (sub_pos.mpr hbr).ne'] at h4
  linarith only [hlen,h3,h4,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hab)]

theorem center_length (p : Shape V d δ) (h : ConvexOn ℝ unit V)
    (hg : Curvature I V g) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : a ∈ half) (hb' : b ∈ half) (hab : a ≤ b)
    (hsize : ∀ x ∈ Icc (-(3/4):ℝ) (3/4), p.U x ≤ 2*d) :
    pathLength a b g ^ 2 ≤ 32*d := by
  have aux {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
      (ha' : a ∈ half) (hb' : b ∈ half) (hab : a ≤ b) (hw : b-a ≤ 1/2) :
      pathLength a b g ^ 2 ≤ 8*d := by
    have h1 := local_sq p h hg ha hb (l := -(3/4)) (r := 3/4)
      ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
      (by linarith [ha'.1]) hab (by linarith [hb'.2])
      (by linarith [ha'.1]) (by linarith [hb'.2])
    linarith only [h1,hsize _ (left_mem_Icc.mpr (by norm_num)),
      hsize _ (right_mem_Icc.mpr (by norm_num))]
  by_cases hlow : b-a ≤ 1/2
  · exact (aux ha hb ha' hb' hab hlow).trans (by linarith [p.d0])
  have ha0 : a ≤ 0 := by linarith [hb'.2]
  have hb0 : 0 ≤ b := by linarith [ha'.1]
  have ht := hg.1.1.ordConnected.out ha hb ⟨ha0,hb0⟩
  have hzero : (0:ℝ) ∈ half := ⟨by norm_num,by norm_num⟩
  have h1 := aux ha ht ha' hzero ha0 (by linarith [ha'.1])
  have h2 := aux ht hb hzero hb' hb0 (by linarith [hb'.2])
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha0).mpr (ac_mass hg ha ht ha0).1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hb0).mpr (ac_mass hg ht hb hb0).1)
  rw [intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le hb0,
    intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hi
  change pathLength a 0 g + pathLength 0 b g = pathLength a b g at hi
  rw [← hi]
  linarith only [h1,h2,sq_nonneg (pathLength a 0 g-pathLength 0 b g)]

end Diagonal.CompactFits

