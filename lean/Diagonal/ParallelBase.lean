-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Strips
public import Diagonal.OneDim
public import Diagonal.Imported.LogConcaveEntropy278.Density

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

open LogConcaveEntropy278 (densityMeasure)
abbrev Plane := ℝ × ℝ
abbrev Prob := ProbabilityMeasure Plane
abbrev M (P : Prob) := (P : Measure Plane)

def Chords (P : Prob) : Prop :=
  ∀ A B C : Set Plane, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    Convex ℝ A → Convex ℝ B → Convex ℝ C →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
    0 < (M P).real A → 0 < (M P).real B →
    Real.exp (a*Real.log ((M P).real A) + b*Real.log ((M P).real B)) ≤ (M P).real C

lemma restrict_box {m : ℕ} {f : Density m} (hf : BoxFunction f) {S : Set (V m)}
    (hm : MeasurableSet S) (hc : Convex ℝ S) : BoxFunction (S.indicator f) := by
  obtain ⟨C,hC⟩ := hf.bound
  have hpos : {x | 0 < S.indicator f x} = S ∩ {x | 0 < f x} := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  refine ⟨indicator_nonneg (fun x _ => hf.nn x),fun x hx => by simp [indicator,hf.off x hx],
    hf.meas.indicator hm,⟨C,fun x => (indicator_le_self' (s := S) (fun y _ => hf.nn y) x).trans
      (hC x)⟩,?_⟩
  rw [hpos]
  refine ⟨hc.inter hf.lc.1,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [indicator_of_mem hx.1,indicator_of_mem hy.1,
    indicator_of_mem (hc hx.1 hy.1 ha hb hab)]
  exact hf.lc.2 hx.2 hy.2 ha hb hab

/-- A candidate pair with strictly positive angle. The dimension is
written in successor form for the section and marginal operations. -/
structure Data where
  n : ℕ
  f : Density (n+1)
  law : IsLaw f
  cube : OnCube f
  i : Fin (n+1)
  j : Fin (n+1)
  ne : i ≠ j
  high : 9/10 ≤ gamma f i j
  pos : 0 < angle f i j

namespace Data
variable (d : Data)

def s := angle d.f d.i d.j
def g := gamma d.f d.i d.j
def u := deviation d.f d.i
def v := deviation d.f d.j
def slope := cov d.f d.i d.j / cov d.f d.j d.j
def offset := mean d.f d.i - d.slope * mean d.f d.j
def sign : ℝ := if 0 ≤ d.offset then 1 else -1
/-- Signed standardized residual. Choose the sign so the intercept
of the regression can only decrease the upper bound on this slice. -/
def W (x : V (d.n+1)) := d.sign * PeakProof.residual d.f d.i d.j d.slope x / (d.u*d.s)
def pair (x : V (d.n+1)) : Plane := (d.W x, x d.j)

lemma sign_abs : |d.sign| = 1 := by unfold sign; split <;> norm_num
lemma sign_ok : 0 ≤ d.sign * d.offset := by unfold sign; split <;> linarith
lemma W_eq (x) : d.W x = d.sign * (x d.i - d.slope*x d.j - d.offset) / (d.u*d.s) := by
  simp only [W,PeakProof.residual,Pi.sub_apply,offset]
  ring

lemma cont : Continuous d.pair := by unfold pair W PeakProof.residual; fun_prop

lemma combo (x y) (a b : ℝ) (hab : a+b=1) :
    d.pair (a • x + b • y) = a • d.pair x + b • d.pair y := by
  ext <;> simp only [pair,W_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  rw [show b = 1-a by linarith]; ring

def prob : Prob :=
  ⟨(densityMeasure volume d.f).map d.pair,
    (Measure.isProbabilityMeasure_map_iff d.cont.measurable.aemeasurable).mpr
      d.law.asLogLaw.law.prob⟩

lemma eval {h : Plane → ℝ} (hh : Measurable h) :
    (∫ x, h x ∂M d.prob) = ∫ x, h (d.pair x) * d.f x := by
  change (∫ x, h x ∂(densityMeasure volume d.f).map d.pair) = _
  rw [integral_map d.cont.measurable.aemeasurable hh.aestronglyMeasurable]
  exact d.law.asLogLaw.law.integral _

lemma event {A : Set Plane} (hA : MeasurableSet A) :
    (M d.prob).real A = ∫ x, (d.pair ⁻¹' A).indicator d.f x := by
  change ((densityMeasure volume d.f).map d.pair).real A = _
  have hs := d.cont.measurable hA
  rw [Measure.real_def,Measure.map_apply d.cont.measurable hA,densityMeasure,
    withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal d.law.integrable.integrableOn
      (ae_of_all _ d.law.nonneg), ENNReal.toReal_ofReal (integral_nonneg d.law.nonneg),
    integral_indicator hs]

lemma test {h : Plane → ℝ} (hh : Continuous h) : Integrable h (M d.prob) := by
  change Integrable h ((densityMeasure volume d.f).map d.pair)
  rw [integrable_map_measure hh.aestronglyMeasurable d.cont.measurable.aemeasurable,
    d.law.asLogLaw.law.integrable_iff]
  obtain ⟨C,hC⟩ := (Q_body (d.n+1)).1.exists_bound_of_continuousOn (hh.comp d.cont).continuousOn
  refine (d.law.integrable.norm.const_mul C).mono'
    ((hh.comp d.cont).aestronglyMeasurable.mul d.law.integrable.aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ Q (d.n+1)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  · simp [d.cube x hx]

lemma box : BoxFunction d.f := box_of_law d.law d.cube

lemma chords : Chords d.prob := by
  intro A B C ha hb hc hA hB hC a b hu hv hab hm
  rw [d.event ha,d.event hb,d.event hc]
  intro hp hq
  have cut {S : Set Plane} (hs : MeasurableSet S) (ht : Convex ℝ S) :
      BoxFunction ((d.pair ⁻¹' S).indicator d.f) := by
    apply restrict_box d.box (d.cont.measurable hs)
    intro x hx y hy r t hr ht' hrt
    rw [mem_preimage,d.combo _ _ _ _ hrt]
    exact ht hx hy hr ht' hrt
  apply pl_box _ (cut ha hA) (cut hb hB) (cut hc hC) hp hq hu hv hab
  intro x y hx hy
  have h₁ : x ∈ d.pair ⁻¹' A := by
    by_contra h
    simp [h] at hx
  have h₂ : y ∈ d.pair ⁻¹' B := by
    by_contra h
    simp [h] at hy
  have h₃ : a • x + b • y ∈ d.pair ⁻¹' C := by
    rw [mem_preimage,d.combo _ _ _ _ hab]
    exact hm _ h₁ _ h₂
  rw [indicator_of_mem h₁] at hx
  rw [indicator_of_mem h₂] at hy
  rw [indicator_of_mem h₁,indicator_of_mem h₂,indicator_of_mem h₃]
  exact d.box.chord hu hv hab _ _ hx hy

lemma res_mean :
    (∫ x, PeakProof.residual d.f d.i d.j d.slope x * d.f x) = 0 := by
  have hi (i) : Integrable (fun x => x i * d.f x) := by
    simpa using moment_int d.law d.cube i 1
  have hc (i) : Integrable (fun x => (x i - mean d.f i) * d.f x) ∧
      (∫ x, (x i - mean d.f i) * d.f x) = 0 := by
    simp only [sub_mul]
    refine ⟨(hi i).sub (d.law.integrable.const_mul _),?_⟩
    rw [integral_sub (hi i) (d.law.integrable.const_mul _),integral_const_mul,d.law.mass,
      mul_one,mean]
    exact sub_self _
  simp only [PeakProof.residual,Pi.sub_apply,sub_mul, mul_assoc]
  simp only [sub_mul] at hc
  rw [integral_sub (hc d.i).1 ((hc d.j).1.const_mul _),integral_const_mul,
    (hc d.i).2,(hc d.j).2]
  ring

lemma mean_zero : (∫ x, x.1 ∂M d.prob) = 0 := by
  rw [d.eval measurable_fst]
  simp only [pair,W,div_mul_eq_mul_div,mul_assoc,integral_div,integral_const_mul,d.res_mean,
    mul_zero,zero_div]

lemma orthogonal : (∫ x, x.1 * x.2 ∂M d.prob) = 0 := by
  have h := LogConcaveEntropy278.Affine.integrable_shifted_mul
    d.law.asLogLaw.law d.law.asLogLaw.moments (mean d.f)
  let r := PeakProof.residual d.f d.i d.j d.slope
  have hr : Integrable (fun x => r x * d.f x) := by
    have hc (k) : Integrable (fun x => (x - mean d.f) k * d.f x) := by
      simp only [Pi.sub_apply,sub_mul]
      have hi : Integrable (fun x => x k * d.f x) := by simpa using moment_int d.law d.cube k 1
      exact hi.sub (d.law.integrable.const_mul _)
    simp only [r,PeakProof.residual,sub_mul,mul_assoc]
    simp only [Pi.sub_apply,sub_mul] at hc ⊢
    exact (hc _).sub ((hc _).const_mul _)
  have hh : (∫ x, r x * x d.j * d.f x) = 0 := by
    have he : (fun x => r x * x d.j * d.f x) = fun x =>
        ((x - mean d.f) d.i * (x - mean d.f) d.j * d.f x -
          d.slope * ((x - mean d.f) d.j * (x - mean d.f) d.j * d.f x)) +
          mean d.f d.j * (r x * d.f x) := by
      ext x
      simp only [r,PeakProof.residual,Pi.sub_apply]
      ring
    rw [he,integral_add ((h d.i d.j).sub' ((h d.j d.j).const_mul d.slope)) (hr.const_mul _),
      integral_sub (h _ _) ((h _ _).const_mul _),integral_const_mul, integral_const_mul]
    change cov d.f d.i d.j - d.slope * cov d.f d.j d.j + mean d.f d.j * _ = 0
    rw [show (∫ x, r x * d.f x) = 0 from d.res_mean,slope,
      div_mul_cancel₀ _ (coord_pos d.law _).ne']
    ring
  rw [d.eval (h := fun x => x.1*x.2) (by fun_prop)]
  change (∫ x, d.W x * x d.j * d.f x) = 0
  simp only [W, div_mul_eq_mul_div, mul_assoc, integral_div,integral_const_mul]
  simp only [r,mul_assoc] at hh
  rw [hh,mul_zero, zero_div]

lemma variance : (∫ x, x.1 ^ 2 ∂M d.prob) = 1 := by
  have hs : d.sign ^ 2 = 1 := by rw [← sq_abs,d.sign_abs,one_pow]
  have hp := dev_pos d.law d.i
  have hq := d.pos
  rw [d.eval (measurable_fst.pow_const 2)]
  simp only [pair,W,div_pow,mul_pow,hs,one_mul,div_mul_eq_mul_div,integral_div,slope,u,s,
    residual_optimal d.law]
  rw [div_self (by positivity)]

lemma bounded : ∃ R : ℝ, ∀ᵐ x ∂M d.prob, |x.1| ≤ R ∧ |x.2| ≤ 1 := by
  obtain ⟨C,hC⟩ := (Q_body (d.n+1)).1.exists_bound_of_continuousOn
    d.cont.fst.continuousOn
  refine ⟨C,?_⟩
  let A := {x : Plane | |x.1| ≤ C ∧ |x.2| ≤ 1}
  have ha : MeasurableSet A := (measurableSet_le measurable_fst.abs measurable_const).inter
    (measurableSet_le measurable_snd.abs measurable_const)
  apply ae_iff.mpr
  change M d.prob Aᶜ = 0
  apply (ENNReal.toReal_eq_zero_iff _).mp _ |>.resolve_right (measure_ne_top _ _)
  rw [← Measure.real_def,d.event ha.compl]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : x ∈ Q (d.n+1)
  · have hb := hC x hx
    rw [Real.norm_eq_abs] at hb
    exact indicator_of_notMem (show x ∉ d.pair ⁻¹' Aᶜ from fun h => h ⟨hb,hx d.j⟩) _
  simp [indicator,d.cube x hx]

end Data
end Diagonal.Parallel
