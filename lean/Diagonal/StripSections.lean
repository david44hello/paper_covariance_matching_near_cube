-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripProjection
public import Diagonal.Imported.LogConcaveEntropy278.Port.TauCeti.Analysis.Convex.Measure
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
variable {n : ℕ}

/-- An essential upper bound on a log-concave density extends to all points,
including support endpoints. -/
lemma of_ae_ceiling {f : Density n} (hf : IsLaw f) {c : ℝ} (hc : 0 < c)
    (ha : ∀ᵐ x, f x ≤ c) (x : V n) : f x ≤ c := by
  let S := {y | 0 < f y}
  have hs : (interior S).Nonempty := by
    apply (hf.concave.1.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
    have hh : Function.support f = S := by
      ext y; exact (hf.nonneg y).lt_iff_ne'.symm
    change 0 < volume S
    rw [← hh, ← integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable, hf.mass]
    norm_num
  have hi : ∀ y ∈ interior S, Real.log (f y) ≤ Real.log c := by
    intro y hy
    by_contra! h
    have hc' := hf.concave.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hy)
    have hne : {z | z ∈ S ∧ Real.log c < Real.log (f z)} ∈ 𝓝 y :=
      inter_mem (mem_interior_iff_mem_nhds.mp hy) (hc'.eventually (lt_mem_nhds h))
    obtain ⟨z, hz, hza⟩ := (Measure.dense_of_ae ha).inter_open_nonempty _ isOpen_interior (show (interior {z | z ∈ S ∧ Real.log c < Real.log (f z)}).Nonempty
        from ⟨y, mem_interior_iff_mem_nhds.mpr hne⟩)
    have hz' : z ∈ S ∧ Real.log c < Real.log (f z) := interior_subset hz
    exact hz'.2.not_ge (Real.log_le_log hz'.1 hza)
  obtain ⟨y,hy⟩ := hs
  by_contra! hx
  have hlog := Real.log_lt_log hc hx
  let g := fun t : ℝ => (1-t)*Real.log (f x) + t*Real.log (f y)
  have hcont : Continuous g := by unfold g; fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.log c < g t :=
    (hcont.continuousWithinAt.tendsto).eventually (lt_mem_nhds (by simpa [g] using hlog))
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,h₀,h₁,h₂⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin) (ht.and he)).exists
  have hz := hf.concave.1.combo_self_interior_mem_interior (show x ∈ S from hc.trans hx)
    hy (sub_nonneg.mpr h₁.le) h₀ (sub_add_cancel _ _)
  have hh := hf.concave.2 (show x ∈ S from hc.trans hx) (interior_subset hy)
    (sub_nonneg.mpr h₁.le) h₀.le (sub_add_cancel _ _)
  exact h₂.not_ge (hh.trans (hi _ hz))

theorem peak_pointwise {f : Density n} {p : ℝ} (hf : IsLaw f) (ho : OnCube f)
    (hp : 0 < p) (hk : Peak f p) (x : V n) : f x ≤ cube n x / p := by
  by_cases hx : x ∈ Q n
  · rw [cube_eq_on hx]
    apply of_ae_ceiling hf (by positivity) _ x
    filter_upwards [hk] with y hy
    by_cases h : y ∈ Q n
    · rwa [cube_eq_on h] at hy
    · rw [ho y h]; positivity
  · rw [ho x hx, cube_off_Q _ hx, zero_div]

variable (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool) {f : Density (n+2)} {p : ℝ}

/-- The upper bound holds on every section, so Lean's default value for
a nonintegrable section is never used, even on the boundary. -/
lemma fill_domination (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p)
    (hk : Peak f p) (y : V 2) (z : V n) :
    f (fill i k s (y,z)) ≤ (Q n).indicator (fun _ => ((2:ℝ)^(n+2))⁻¹ / p) z := by
  by_cases hx : fill i k s (y,z) ∈ Q (n+2)
  · have h := peak_pointwise hf ho hp hk (fill i k s (y,z))
    rw [cube_eq_on hx] at h
    rwa [indicator_of_mem (((fill_cube i k s y z).mp hx).2)]
  · rw [ho _ hx]
    apply indicator_nonneg
    intros; positivity

theorem fill_integrable (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p)
    (hk : Peak f p) (y : V 2) :
    Integrable (fun z => f (fill i k s (y,z))) := by
  have hi : Integrable ((Q n).indicator (fun _ => ((2:ℝ)^(n+2))⁻¹ / p)) :=
    (integrable_indicator_iff (box_compact n).measurableSet).mpr
      (integrableOn_const (box_compact n).measure_lt_top.ne)
  have hm := (hf.upper.measurable.comp (fill_measure i k s).measurable).comp
    (measurable_const (a := y) |>.prodMk (measurable_id (α := V n)))
  apply hi.mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]
      using fill_domination i k s hf ho hp hk y z


/-- The two-variable q used by SectionLaw. -/
def sectionQ (f : Density (n+2)) (p u w : ℝ) :=
  diamondQ i k s f p ![u,w]

theorem diamondQ_measurable (hf : IsLaw f) (p : ℝ) :
    Measurable (diamondQ i k s f p) := by
  have hm := hf.upper.measurable.comp (fill_measure i k s).measurable
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

theorem sectionQ_measurable (hf : IsLaw f) (p : ℝ) :
    Measurable (Function.uncurry (sectionQ i k s f p)) := by
  have hm : Measurable (fun x : ℝ × ℝ => (![x.1,x.2] : V 2)) := by
    apply measurable_pi_iff.mpr
    intro a
    fin_cases a <;> simp <;> fun_prop
  exact (diamondQ_measurable i k s hf p).comp hm

lemma sectionQ_nonneg (hf : IsLaw f) (hp : 0 < p) (u w : ℝ) :
    0 ≤ sectionQ i k s f p u w :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => hf.nonneg _)

lemma sectionQ_support (ho : OnCube f) (p u w : ℝ) (h : 1 < |u|+|w|) :
    sectionQ i k s f p u w = 0 := by
  have hh : ∀ z, f (fill i k s (![u,w],z)) = 0 := by
    intro z
    apply ho
    rw [fill_cube]
    exact fun hm => h.not_ge hm.1
  simp [sectionQ, diamondQ, hh]

lemma sectionQ_le_one (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p)
    (u w : ℝ) : sectionQ i k s f p u w ≤ 1 := by
  have hi : Integrable ((Q n).indicator (fun _ => ((2:ℝ)^(n+2))⁻¹ / p)) :=
    (integrable_indicator_iff (box_compact n).measurableSet).mpr
      (integrableOn_const (box_compact n).measure_lt_top.ne)
  have h := integral_mono (fill_integrable i k s hf ho hp hk ![u,w]) hi
    (fill_domination i k s hf ho hp hk ![u,w])
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 4*p by positivity)).trans
  rw [integral_indicator_const _ (box_compact n).measurableSet, smul_eq_mul,
    box_volume, pow_add]
  field_simp
  norm_num

theorem sectionQ_integrable (hf : IsLaw f) (p : ℝ) :
    Integrable (Function.uncurry (sectionQ i k s f p)) (volume.prod volume) := by
  have hm := (volume_preserving_piFinTwo (fun _ => ℝ)).symm _
  exact hm.integrable_comp_of_integrable (diamondQ_int i k s hf.integrable p)

theorem sectionQ_mass (hf : IsLaw f) (p : ℝ) :
    (∫ u, ∫ w, sectionQ i k s f p u w) = 2*p := by
  rw [← diamondQ_mass i k s hf p,
    ← ((volume_preserving_piFinTwo (fun _ => ℝ)).symm _).integral_comp']
  exact (integral_prod _ (sectionQ_integrable i k s hf p)).symm

end StripProof
end Diagonal
