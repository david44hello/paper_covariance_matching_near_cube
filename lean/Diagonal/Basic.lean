-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Imported.LogConcaveEntropy278.LiftTV

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

variable {n : ℕ} {f g : Density n} {K : Set (V n)}

theorem Body.volume_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hK.2.2).ne'
    hK.1.measure_lt_top.ne

theorem Body.isLaw (hK : Body K) : IsLaw (uniform K) := by
  have hpos := hK.volume_pos
  refine ⟨fun x => ?_, ?_, hK.1.isClosed.upperSemicontinuous_indicator
    (inv_nonneg.mpr hpos.le), ?_⟩
  · by_cases hx : x ∈ K <;> simp [uniform, hx, hpos.le]
  · rw [uniform, integral_indicator_const _ hK.1.measurableSet, smul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  · have he : {x | 0 < uniform K x} = K := by
      ext x
      by_cases hx : x ∈ K <;> simp [uniform, hx, hpos]
    rw [he]
    refine ⟨hK.2.1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [uniform, indicator_of_mem hx, indicator_of_mem hy,
      indicator_of_mem (hK.2.1 hx hy ha hb hab), smul_eq_mul]
    rw [← add_mul, hab, one_mul]

theorem Q_eq (n : ℕ) : Q n = Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
  ext x
  simp only [Q, mem_ofPred_eq, abs_le, mem_Icc, Pi.le_def, forall_and]

theorem volume_Q (n : ℕ) : volume.real (Q n) = 2 ^ n := by
  norm_num [Q_eq, Measure.real_def, Real.volume_Icc_pi]

theorem Q_body (n : ℕ) : Body (Q n) := by
  refine ⟨by rw [Q_eq]; exact isCompact_Icc, by rw [Q_eq]; exact convex_Icc _ _,
    0, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset
    ((isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).mem_nhds
      (show (0 : V n) ∈ Set.univ.pi (fun _ => Ioo (-1 : ℝ) 1) by simp [Set.mem_pi]))
  exact fun x hx i => abs_le.mpr (Ioo_subset_Icc_self (hx i (mem_univ i)))

theorem cube_isLaw (n : ℕ) : IsLaw (cube n) := (Q_body n).isLaw

theorem tv_nonneg (f g : Density n) : 0 ≤ tv f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem tv_overlap (hf : IsLaw f) (hg : IsLaw g) :
    tv f g = 1 - ∫ x, min (f x) (g x) :=
  LogConcaveEntropy278.tv_eq_one_sub_integral_min hf.mass hg.mass

theorem tv_le_one (hf : IsLaw f) (hg : IsLaw g) : tv f g ≤ 1 := by
  rw [tv_overlap hf hg]
  exact sub_le_self _ (integral_nonneg fun x => le_min (hf.nonneg x) (hg.nonneg x))

theorem centered_linearError (h : Centered f) :
    linearError f = 2 * tv f (cube n) := by
  unfold Centered at h
  simp only [linearError, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
    sub_zero, tv, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem cube_eq_on {x : V n} (hx : x ∈ Q n) : cube n x = ((2 : ℝ)^n)⁻¹ := by
  rw [cube, uniform, indicator_of_mem hx, volume_Q]

theorem cube_off_Q : OnCube (cube n) := by
  intro x hx
  simp [cube, uniform, hx]

theorem peak_iff (ho : OnCube f) (p : ℝ) : Peak f p ↔
    ∀ᵐ x ∂(volume.restrict (Q n)), (2 : ℝ)^n * f x ≤ 1 / p := by
  rw [Peak, ae_restrict_iff' (Q_body n).1.measurableSet]
  have h : ∀ x ∈ Q n, f x ≤ cube n x / p ↔ (2 : ℝ)^n * f x ≤ 1 / p := by
    intro x hx
    rw [cube_eq_on hx, ← mul_le_mul_iff_right₀ (show (0:ℝ) < 2^n by positivity),
      ← mul_div_assoc, mul_inv_cancel₀ (by positivity)]
  constructor
  · exact fun he => he.mono fun x hx hq => (h x hq).mp hx
  · refine fun he => he.mono fun x hx => ?_
    by_cases hq : x ∈ Q n
    · exact (h x hq).mpr (hx hq)
    · simp [ho x hq, cube_off_Q x hq]

end Diagonal
