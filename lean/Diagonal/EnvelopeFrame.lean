-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeGaussian
public import Diagonal.Frames
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope
open LogConcaveEntropy278.Affine

variable {n : ℕ} {f : Density n}

/-- The coordinates in which T is the reference cube. -/
def normalizedCov (f : Density n) (T : Frame n) : Sq n :=
  mat T.symm * ((3 : ℝ) • cov f) * (mat T.symm)ᵀ

abbrev Choice (f : Density n) := {A : Frame n // Matched f A}

def hit (T A : Frame n) : ℝ := ∫ x in T '' Q n, reference A x

def best (f : Density n) (T : Frame n) : ℝ := ⨆ A : Choice f, hit T A.val

theorem img_meas (A : Frame n) : MeasurableSet (A '' Q n) :=
  ((Q_body n).1.image A.toContinuousLinearEquiv.continuous).measurableSet

theorem hit_mem (T A : Frame n) : hit T A ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg (fun x => (reference_isLaw A).nonneg x),
    (setIntegral_le_integral (reference_isLaw A).integrable
      (Eventually.of_forall (reference_isLaw A).nonneg)).trans_eq (reference_isLaw A).mass⟩

theorem hit_le_best (T : Frame n) (A : Choice f) : hit T A.val ≤ best f T :=
  le_ciSup (f := fun A : Choice f => hit T A.val)
    ⟨1, by rintro _ ⟨a, rfl⟩; exact (hit_mem T _).2⟩ A

theorem best_mem (hf : IsLaw f) (T : Frame n) : best f T ∈ Icc (0 : ℝ) 1 := by
  let _ := hf.hasMatch
  obtain ⟨A⟩ := hf.hasMatch
  exact ⟨(hit_mem T _).1.trans (hit_le_best T A), ciSup_le fun _ => (hit_mem T _).2⟩

theorem tv_triangle {g h : Density n} (hf : IsLaw f) (hg : IsLaw g) (hh : IsLaw h) :
    tv f h ≤ tv f g + tv g h := by
  unfold tv
  rw [← add_div, ← integral_add (f := fun x => |f x - g x|) (g := fun x => |g x - h x|) (hf.integrable.sub hg.integrable).abs
    (hg.integrable.sub hh.integrable).abs]
  exact div_le_div_of_nonneg_right (integral_mono (hf.integrable.sub hh.integrable).abs
    ((hf.integrable.sub hg.integrable).abs.add (hg.integrable.sub hh.integrable).abs)
    (fun x => abs_sub_le _ _ _)) (by norm_num)

theorem mass_close {g : Density n} (hf : IsLaw f) (hg : IsLaw g) (s : Set (V n)) :
    |(∫ x in s, f x) - ∫ x in s, g x| ≤ 2 * tv f g := by
  rw [← integral_sub hf.integrable.integrableOn hg.integrable.integrableOn, tv, mul_div_cancel₀ _ two_ne_zero]
  exact abs_integral_le_integral_abs.trans (setIntegral_le_integral
    (hf.integrable.sub hg.integrable).abs (Eventually.of_forall fun _ => abs_nonneg _))

theorem vol_frame (A : Frame n) :
    volume.real (A '' Q n) = |(mat A).det| * 2 ^ n := by
  have hv : volume (A '' Q n) =
      ENNReal.ofReal |(A : V n →ₗ[ℝ] V n).det| * volume (Q n) := by
    simpa using Measure.addHaar_image_linearMap (volume : Measure (V n))
      (A : V n →ₗ[ℝ] V n) (Q n)
  rw [Measure.real_def, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    mat_det, ← Measure.real_def, volume_Q]

theorem vol_frame_pos (A : Frame n) : 0 < volume.real (A '' Q n) := by
  rw [vol_frame, mat_det]
  exact mul_pos (abs_pos.mpr (det_ne_zero A)) (by positivity)

theorem vol_ratio (T : Frame n) (A : Choice f) :
    volume.real (A.val '' Q n) / volume.real (T '' Q n) =
      Real.sqrt (normalizedCov f T).det := by
  have h : (3 : ℝ) • cov f = mat A.val * (mat A.val)ᵀ := by
    rw [← reference_cov, A.property]
  rw [vol_frame, vol_frame, mul_div_mul_right _ _ (by positivity), normalizedCov, h,
    det_mul, det_mul, det_mul, det_transpose, det_transpose,
    mat_det, mat_det, mat_det, T.det_coe_symm]
  rw [show (T.toLinearMap.det)⁻¹ * (A.val.toLinearMap.det * A.val.toLinearMap.det) *
      T.toLinearMap.det⁻¹ = (A.val.toLinearMap.det / T.toLinearMap.det)^2 by ring,
    Real.sqrt_sq_eq_abs, abs_div]

/-- Both overlap conventions for two uniform laws. -/
theorem ref_hits (T A : Frame n) :
    (∫ x in A '' Q n, reference T x) =
        (volume.real (A '' Q n) / volume.real (T '' Q n)) * hit T A ∧
    1 - tv (reference T) (reference A) =
        min (volume.real (A '' Q n) / volume.real (T '' Q n)) 1 * hit T A := by
  let S := T '' Q n
  let R := A '' Q n
  let r := volume.real R / volume.real S
  have hv : 0 < volume.real R := vol_frame_pos A
  have hw : 0 < volume.real S := vol_frame_pos T
  have he : r * (volume.real R)⁻¹ = (volume.real S)⁻¹ := by
    unfold r
    field_simp
  have h₁ (x : V n) : R.indicator (reference T) x = r * S.indicator (reference A) x := by
    change R.indicator (uniform S) x = r * S.indicator (uniform R) x
    by_cases hx : x ∈ R <;> by_cases hy : x ∈ S <;> simp [uniform, hx, hy, he]
  have h₂ (x : V n) :
      min (reference T x) (reference A x) = min r 1 * S.indicator (reference A) x := by
    change min (uniform S x) (uniform R x) = min r 1 * S.indicator (uniform R) x
    by_cases hx : x ∈ R
    · by_cases hy : x ∈ S
      · simp only [uniform, indicator_of_mem hx, indicator_of_mem hy,
          min_mul_of_nonneg _ _ (inv_nonneg.mpr hv.le), he, one_mul]
      · simp [uniform, hx, hy, hv.le]
    · by_cases hy : x ∈ S <;> simp [uniform, hx, hy, hw.le]
  constructor
  · rw [hit, ← integral_indicator (img_meas A), ← integral_indicator (img_meas T),
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall h₁)
  · rw [tv_overlap (reference_isLaw T) (reference_isLaw A), sub_sub_cancel, hit,
      ← integral_indicator (img_meas T), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall h₂)

def cost (f : Density n) (T : Frame n) : ℝ :=
  2 * tv f (reference T) + |Real.sqrt (normalizedCov f T).det - 1|

private theorem mult_error {r s x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : |s - 1| ≤ |r - 1|) : |s * x - x| ≤ |r - 1| := by
  rw [← sub_one_mul, abs_mul, abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hs

theorem tv_hit (hf : IsLaw f) (T : Frame n) (A : Choice f) :
    |1 - tv f (reference A.val) - hit T A.val| ≤ cost f T := by
  have hT := reference_isLaw T
  have hA := reference_isLaw A.val
  have h := (ref_hits T A.val).2
  rw [vol_ratio T A] at h
  refine (abs_sub_le _ (1 - tv (reference T) (reference A.val)) _).trans
    (add_le_add ?_ ?_)
  · have hsym : tv (reference T) f = tv f (reference T) := by
      simp only [tv, abs_sub_comm (reference T _)]
    have hh := tv_triangle hT hf hA
    rw [hsym] at hh
    have hh' := tv_triangle hf hT hA
    have hn := tv_nonneg f (reference T)
    rw [abs_le]
    constructor <;> linarith
  · rw [h]
    apply mult_error (hit_mem T A.val)
    rcases le_total (Real.sqrt (normalizedCov f T).det) 1 with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', sub_self, abs_zero]; exact abs_nonneg _

theorem escape_hit (hf : IsLaw f) (T : Frame n) (A : Choice f) :
    |1 - (∫ x in (A.val '' Q n)ᶜ, f x) - hit T A.val| ≤ cost f T := by
  have h := (ref_hits T A.val).1
  rw [vol_ratio T A] at h
  have he := integral_add_compl (img_meas A.val) hf.integrable
  rw [hf.mass] at he
  rw [show 1 - (∫ x in (A.val '' Q n)ᶜ, f x) = ∫ x in A.val '' Q n, f x by linarith]
  refine (abs_sub_le _ (∫ x in A.val '' Q n, reference T x) _).trans
    (add_le_add (mass_close hf (reference_isLaw T) _) ?_)
  rw [h]
  exact mult_error (hit_mem _ _) le_rfl

theorem best_error (hf : IsLaw f) (T : Frame n) {a : Choice f → ℝ}
    (ha : ∀ A, 0 ≤ a A) (h : ∀ A, |1 - a A - hit T A.val| ≤ cost f T) :
    |1 - (⨅ A, a A) - best f T| ≤ cost f T := by
  let _ := hf.hasMatch
  have hlo : BddBelow (range a) := ⟨0, by rintro _ ⟨i, rfl⟩; exact ha i⟩
  have hu : best f T ≤ 1 - (⨅ A, a A) + cost f T := by
    apply ciSup_le
    intro A
    linarith [(abs_le.mp (h A)).1, ciInf_le hlo A]
  have hl : 1 - best f T - cost f T ≤ ⨅ A, a A := by
    refine le_ciInf fun A => ?_
    linarith [(abs_le.mp (h A)).2, hit_le_best T A]
  rw [abs_le]
  constructor <;> linarith

theorem dc_best (hf : IsLaw f) (T : Frame n) :
    |1 - dc f - best f T| ≤ cost f T :=
  best_error hf T (a := fun A => tv f (reference A.val)) (fun _ => tv_nonneg _ _) (tv_hit hf T)

theorem ec_best (hf : IsLaw f) (T : Frame n) :
    |1 - ec f - best f T| ≤ cost f T :=
  best_error hf T (a := fun A => ∫ x in (A.val '' Q n)ᶜ, f x)
    (fun _ => integral_nonneg hf.nonneg) (escape_hit hf T)

end Envelope
end Diagonal
