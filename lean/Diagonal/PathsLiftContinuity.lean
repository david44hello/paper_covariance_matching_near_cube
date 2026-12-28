-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftRegular
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable {i : Fin (n+1)} {t : ℝ}

theorem nonneg_section (hf : IsLaw f) (i : Fin (n+1)) (t : ℝ) (x : V n) :
    0 ≤ sectionAt f i t x := hf.nonneg _

theorem support_section (ho : OnCube f) (i : Fin (n+1)) (t : ℝ) :
    OnCube (sectionAt f i t) :=
  fun _ hx => ho _ (fun hu => hx (fun j => by simpa using hu (i.succAbove j)))

def excess (f : Density (n+1)) (i : Fin (n+1)) (t s : ℝ) (x : V n) :=
  max (sectionAt f i s x - sectionAt f i t x) 0

theorem excess_limit (hf : IsLaw f) (i : Fin (n+1)) (t : ℝ) (x : V n) :
    Tendsto (fun s => excess f i t s x) (𝓝 t) (𝓝 0) := by
  have h : Continuous (fun s : ℝ => (i.insertNth s x : V (n+1))) := by
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨continuous_id,fun _ => continuous_const⟩
  have hc : UpperSemicontinuous (fun s => sectionAt f i s x) := hf.upper.comp h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (le_max_right _ _)
  intro b hb
  have hm := hc t (b+sectionAt f i t x) (by simpa using hb)
  filter_upwards [hm] with s hs
  exact max_lt ((sub_lt_iff_lt_add).mpr hs) hb

theorem excess_all (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (t : ℝ) :
    (∀ s, Integrable (excess f i t s)) ∧
    Tendsto (fun s => ∫ x, excess f i t s x) (𝓝 t) (𝓝 0) := by
  have h := OneDim.Projection.box_of_law hf ho
  obtain ⟨C,hC⟩ := h.bound
  let D := (Q n).indicator (fun _ => C)
  have hd : Integrable D :=
    (integrableOn_const (Q_body n).1.measure_lt_top.ne).integrable_indicator
      (Q_body n).1.measurableSet
  have hm (s) : Measurable (excess f i t s) :=
    ((h.slice i s).meas.sub (h.slice i t).meas).max measurable_const
  have hle (s) : ∀ᵐ x, ‖excess f i t s x‖ ≤ D x := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ excess f i t s x from le_max_right _ _)]
    by_cases hx : x ∈ Q n
    · unfold D
      rw [indicator_of_mem hx]
      exact (max_le (sub_le_self _ (nonneg_section hf i t x)) (nonneg_section hf i s x)).trans
        (hC _)
    simp [D,hx,excess,support_section ho i s _ hx,support_section ho i t _ hx]
  refine ⟨fun s => hd.mono' (hm s).aestronglyMeasurable (hle s),?_⟩
  have hh := tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    (Eventually.of_forall hle) hd (Eventually.of_forall (excess_limit hf i t))
  simpa using hh

/-- Interior L¹ continuity of the actual unnormalized sections.
Upper semicontinuity controls the positive part. The exact marginal
mass identity controls the other part. -/
theorem section_L1 (hf : IsLaw f) (ho : OnCube f)
    (ht : t ∈ interior {x | 0 < marginal f i x}) :
    Tendsto (fun s => ∫ x, |sectionAt f i s x - sectionAt f i t x|) (𝓝 t) (𝓝 0) := by
  obtain ⟨hi,he⟩ := excess_all hf ho i t
  have h (s) := ((OneDim.Projection.box_of_law hf ho).slice i s).int
  have heq (s : ℝ) : (∫ x, |sectionAt f i s x - sectionAt f i t x|) =
      2*(∫ x, excess f i t s x) - (marginal f i s - marginal f i t) := by
    unfold marginal
    rw [← integral_const_mul,← integral_sub (h s) (h t)]
    erw [← integral_sub ((hi s).const_mul _) ((h s).sub (h t))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply,excess]
    rcases le_total (sectionAt f i t x) (sectionAt f i s x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  simp_rw [heq]
  simpa only [mul_zero,sub_self] using (he.const_mul 2).sub
    ((marginal_cont hf ho ht).tendsto.sub_const (marginal f i t))

theorem section_test (hf : IsLaw f) (ho : OnCube f)
    (ht : t ∈ interior {x | 0 < marginal f i x}) {W : Density n} {K : ℝ}
    (hw : Measurable W) (hb : ∀ x ∈ Q n, |W x| ≤ K) :
    ContinuousAt (fun s => ∫ x, W x * sectionAt f i s x) t := by
  have h (s) := ((OneDim.Projection.box_of_law hf ho).slice i s).int
  have hi (s) : Integrable (fun x => W x * sectionAt f i s x) := by
    refine ((h s).const_mul K).mono' (hw.aestronglyMeasurable.mul (h s).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Q n
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg_section hf _ _ _)]
      exact mul_le_mul_of_nonneg_right (hb _ hx) (nonneg_section hf _ _ _)
    simp [support_section ho i s _ hx]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : K * 0 < ε := by simpa using hε
  filter_upwards [((section_L1 hf ho ht).const_mul K).eventually (gt_mem_nhds he)] with s hs
  rw [Real.dist_eq,← integral_sub (hi s) (hi t),← Real.norm_eq_abs]
  rw [← integral_const_mul] at hs
  refine (norm_integral_le_integral_norm _).trans_lt
    (lt_of_le_of_lt (integral_mono ((hi s).sub (hi t)).norm
      (((h s).sub (h t)).abs.const_mul _) ?_) hs)
  intro x
  simp only [Pi.sub_apply,← mul_sub,Real.norm_eq_abs,abs_mul]
  by_cases hx : x ∈ Q n
  · exact mul_le_mul_of_nonneg_right (hb _ hx) (abs_nonneg _)
  simp [support_section ho i s _ hx,support_section ho i t _ hx]

end Diagonal.Paths.Lifting
