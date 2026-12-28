-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OneDimPrekopa

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace BoxProjection
open OneDim.Projection
variable {m : ℕ} {F : ℝ × V m → ℝ}

/-- A single parameter and a bounded integration variable of arbitrary
dimension. Only the latter is required to be supported on the cube. -/
theorem marginal (hmeas : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hoff : ∀ t, OnCube (fun z => F (t,z))) (hbound : ∃ C, ∀ x, F x ≤ C)
    (hc : ConcaveOn ℝ {x | 0 < F x} (fun x => Real.log (F x))) :
    ConcaveOn ℝ {u | 0 < ∫ z, F (u,z)} (fun u => Real.log (∫ z, F (u,z))) := by
  have hb (t : ℝ) : BoxFunction (fun z => F (t,z)) := by
    obtain ⟨C,hC⟩ := hbound
    refine ⟨fun z => hn _,hoff t,hmeas.comp (measurable_const.prodMk measurable_id),
      ⟨C,fun z => hC _⟩,?_,?_⟩
    · intro x hx y hy a b ha hb hab
      have h : 0 < F (a • (t,x) + b • (t,y)) := hc.1 hx hy ha hb hab
      change 0 < F (t, a • x + b • y)
      simpa only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab,one_smul] using h
    · intro x hx y hy a b ha hb hab
      have h := hc.2 (x := (t,x)) (y := (t,y)) hx hy ha hb hab
      simpa only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab,one_smul] using h
  have h (t u a b : ℝ) (ht : 0 < ∫ z, F (t,z)) (hu : 0 < ∫ z, F (u,z))
      (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a+b=1) :
      Real.exp (a * Real.log (∫ z, F (t,z)) + b * Real.log (∫ z, F (u,z))) ≤
        ∫ z, F (a • t + b • u,z) := by
    apply pl_box m (hb t) (hb u) (hb _) ht hu ha hb' hab
    intro x y hx hy
    exact ⟨hc.1 (x := (t,x)) (y := (u,y)) hx hy ha hb' hab,
      hc.2 (x := (t,x)) (y := (u,y)) hx hy ha hb' hab⟩
  refine ⟨fun t ht u hu a b ha hb' hab => (Real.exp_pos _).trans_le (h t u a b ht hu ha hb' hab),?_⟩
  intro t ht u hu a b ha hb' hab
  have h' := Real.log_le_log (Real.exp_pos _) (h t u a b ht hu ha hb' hab)
  rw [Real.log_exp] at h'
  exact h'

end BoxProjection
end Diagonal
