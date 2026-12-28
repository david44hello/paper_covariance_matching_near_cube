-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BoundedProjection
public import Diagonal.StripDistance
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
open PeakProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

def fiber (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool) (w : ℝ) (y : ℝ × V n) :=
  fill i k s (![y.1,w],y.2)

lemma fiber_combo (w : ℝ) (x y : ℝ × V n) (a b : ℝ) (hab : a+b=1) :
    fiber i k s w (a • x + b • y) = a • fiber i k s w x + b • fiber i k s w y := by
  ext j
  by_cases hj : j = i
  · subst j; simp [fiber,fill]; linear_combination -w*hab
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  by_cases hj : j = k
  · subst j
    cases s <;> simp [fiber,fill,orient] <;> nlinarith [congrArg (fun t => t*w) hab]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  simp [fiber,fill]

/-- The section law needed for the one-dimensional interpolation lemmas. -/
theorem sectionQ_law (hf : IsLaw f) (ho : OnCube f)
    (hp : 0 < p) (hk : Peak f p) : SectionLaw (sectionQ i k s f p) := by
  refine ⟨sectionQ_measurable i k s hf p, sectionQ_nonneg i k s hf hp,
    sectionQ_le_one i k s hf ho hp hk, sectionQ_support i k s ho p, ?_⟩
  intro w
  let L := fiber i k s w
  let g := fun y => (4*p)*f (L y)
  have hm : Measurable L := by
    have h : Measurable (fun x : ℝ × V n => (![x.1,w] : V 2)) := by
      apply measurable_pi_iff.mpr
      intro j; fin_cases j <;> simp
      fun_prop
    exact (fill_measure i k s).measurable.comp (h.prodMk measurable_snd)
  have hmeas : Measurable g := measurable_const.mul (hf.upper.measurable.comp hm)
  have hpos : 0 < 4*p := by positivity
  have hnn : ∀ x, 0 ≤ g x := fun _ => mul_nonneg hpos.le (hf.nonneg _)
  have hoff (t : ℝ) : OnCube (fun z => g (t,z)) := by
    intro z hz
    have hn : L (t,z) ∉ Q (n+2) := fun hx => hz (((fill_cube i k s ![t,w] z).mp hx).2)
    simp only [g, ho _ hn, mul_zero]
  obtain ⟨C,hC⟩ := (OneDim.Projection.box_of_law hf ho).bound
  have hbnd : ∃ D, ∀ x, g x ≤ D := ⟨4*p*C,fun _ => mul_le_mul_of_nonneg_left (hC _) hpos.le⟩
  have he : ∀ u, sectionQ i k s f p u w = ∫ z, g (u,z) := by
    intro u; unfold g; rw [integral_const_mul]; rfl
  simp_rw [he]
  apply BoxProjection.marginal (F := g) hmeas hnn hoff hbnd
  have hc : ∀ x, 0 < g x ↔ 0 < f (L x) := fun _ => mul_pos_iff_of_pos_left hpos
  have hh : Convex ℝ {x | 0 < g x} := by
    intro x hx y hy a b ha hb hab
    apply (hc _).mpr
    dsimp [L]
    rw [fiber_combo i k s w x y a b hab]
    exact hf.concave.1 ((hc _).mp hx) ((hc _).mp hy) ha hb hab
  refine ⟨hh,?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := (hc x).mp hx
  have h2 := (hc y).mp hy
  have h3 := (hc _).mp (hh hx hy ha hb hab)
  have h := hf.concave.2 h1 h2 ha hb hab
  simp only [g, smul_eq_mul, Real.log_mul hpos.ne' h1.ne',
    Real.log_mul hpos.ne' h2.ne', Real.log_mul hpos.ne' h3.ne']
  have heq : L (a • x + b • y) = a • L x + b • L y := fiber_combo i k s w x y a b hab
  rw [heq]
  simp only [smul_eq_mul] at h
  linarith [congrArg (fun t => t * Real.log (4*p)) hab]

end StripProof
end Diagonal
