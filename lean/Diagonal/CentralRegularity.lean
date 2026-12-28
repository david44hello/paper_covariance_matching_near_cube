-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.SectionGain
public import Diagonal.Affinity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
open StripProof
variable {n : ℕ}

/-- Dominated upper semicontinuity of parameterized integrals. -/
theorem upper_integral {F : ℝ → V n → ℝ} {B : V n → ℝ}
    (hc : ∀ z, UpperSemicontinuous (fun u => F u z))
    (hi : ∀ u, Integrable (F u)) (hn : ∀ u z, 0 ≤ F u z)
    (hb : Integrable B) (hd : ∀ u z, F u z ≤ B z) :
    UpperSemicontinuous (fun u => ∫ z, F u z) := by
  intro u r hr
  let g (v : ℝ) (z : V n) := max (F v z - F u z) 0
  have hg (v : ℝ) : Integrable (g v) := ((hi v).sub (hi u)).pos_part
  have hh (v : ℝ) : ∀ᵐ z, ‖g v z‖ ≤ B z := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g v z from le_max_right _ _)]
    exact max_le ((sub_le_self _ (hn u z)).trans (hd v z)) ((hn v z).trans (hd v z))
  have ht (z : V n) : Tendsto (fun v => g v z) (𝓝 u) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (le_max_right _ _), ?_⟩
    intro a ha
    filter_upwards [hc z u (F u z + a) (lt_add_of_pos_right _ ha)] with v hv
    exact max_lt (by linarith) ha
  have ht' := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 u) (F := g) (f := fun _ => (0 : ℝ)) B
    (Eventually.of_forall fun v => (hg v).aestronglyMeasurable) (Eventually.of_forall hh)
    hb (ae_of_all _ ht)
  rw [integral_zero] at ht'
  filter_upwards [ht'.eventually_lt_const (sub_pos.mpr hr)] with v hv
  have h := integral_mono ((hi v).sub (hi u)) (hg v) (fun _ => le_max_left _ _)
  rw [integral_sub' (hi v) (hi u)] at h
  linarith

def patch (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
    (y : ℝ × V (n+1)) : V (n+2) :=
  fill i k s (![y.1,y.2 0], fun l => y.2 l.succ)

variable (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p : ℝ}

theorem patch_combo (x y : ℝ × V (n+1)) (a b : ℝ) :
    patch i k s (a • x + b • y) = a • patch i k s x + b • patch i k s y := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [patch,fill]
    ring
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  by_cases hj : j = k
  · subst j
    cases s <;> simp [patch,fill,orient] <;> ring
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  simp [patch,fill]

theorem patch_cont : Continuous (patch i k s) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simp only [patch, fill, Fin.insertNth_apply_same, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  by_cases hj : j = k
  · subst j
    cases s <;> simp [patch, fill, orient] <;> fun_prop
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  simp only [patch,fill,Fin.insertNth_apply_succAbove]
  fun_prop

structure MarginalShape (m : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ m u
  upper : UpperSemicontinuous m
  concave : ConcaveOn ℝ {u | 0 < m u} (fun u => Real.log (m u))

theorem shape (hf : IsLaw f) (ho : OnCube f)
    (hp : 0 < p) (hk : Peak f p) :
    MarginalShape (marginal (sectionQ i k s f p)) := by
  let F (x : ℝ × V (n+1)) := f (patch i k s x)
  let B := (Q (n+1)).indicator (fun _ => ((2:ℝ)^(n+2))⁻¹ / p)
  have hup : UpperSemicontinuous F := hf.upper.comp (patch_cont i k s)
  have hdom (u : ℝ) (z : V (n+1)) : F (u,z) ≤ B z := by
    by_cases h : patch i k s (u,z) ∈ Q (n+2)
    · have hx := (fill_cube i k s ![u,z 0] (fun l => z l.succ)).mp h
      have hz : z ∈ Q (n+1) := by
        intro l
        cases l using Fin.cases with
        | zero =>
          have h' : |u| + |z 0| ≤ 1 := hx.1
          linarith [abs_nonneg u]
        | succ l => exact hx.2 l
      have h' := peak_pointwise hf ho hp hk (patch i k s (u,z))
      rw [cube_eq_on h] at h'
      rw [show B z = _ from indicator_of_mem hz _]
      exact h'
    · unfold F
      rw [ho _ h]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hB : Integrable B :=
    (integrable_indicator_iff (Q_body (n+1)).1.measurableSet).mpr
      (integrableOn_const (Q_body (n+1)).1.measure_lt_top.ne)
  have hi (u : ℝ) : Integrable (fun z => F (u,z)) := by
    refine hB.mono' (hup.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F (u,z) from hf.nonneg _)]
    exact hdom _ _
  let m (u : ℝ) := ∫ z, F (u,z)
  have hu : UpperSemicontinuous m :=
    upper_integral (F := fun u z => F (u,z))
      (fun z => hup.comp (continuous_id.prodMk continuous_const)) hi
      (fun _ _ => hf.nonneg _) hB hdom
  have hm (u : ℝ) : marginal (sectionQ i k s f p) u = 4*p * m u := by
    unfold m marginal
    rw [Affinity.integrate_split (hi u) 0, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    unfold sectionQ diamondQ
    rfl
  have hconc : ConcaveOn ℝ {u | 0 < m u} (fun u => Real.log (m u)) := by
    have hoff (u : ℝ) : OnCube (fun z => F (u,z)) := by
      intro z hz
      have h := hdom u z
      rw [show B z = 0 from indicator_of_notMem hz _] at h
      exact le_antisymm h (hf.nonneg _)
    obtain ⟨C,hC⟩ := (OneDim.Projection.box_of_law hf ho).bound
    apply BoxProjection.marginal (F := F) hup.measurable (fun _ => hf.nonneg _)
      hoff ⟨C, fun _ => hC _⟩
    refine ⟨?_,?_⟩
    · intro x hx y hy a b ha hb hab
      change 0 < f (patch i k s _)
      rw [patch_combo]
      exact hf.concave.1 hx hy ha hb hab
    · intro x hx y hy a b ha hb hab
      dsimp only [F]
      rw [patch_combo]
      exact hf.concave.2 hx hy ha hb hab
  have hc : 0 < 4*p := by positivity
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [hm]
    exact mul_nonneg hc.le (integral_nonneg fun _ => hf.nonneg _)
  · intro x y hy
    rw [hm] at hy
    filter_upwards [hu x _ ((lt_div_iff₀' hc).mpr hy)] with v hv
    rw [hm]
    exact (lt_div_iff₀' hc).mp hv
  · have hs : {u | 0 < marginal (sectionQ i k s f p) u} = {u | 0 < m u} := by
      ext u
      simp only [mem_ofPred_eq, hm, mul_pos_iff_of_pos_left hc]
    rw [hs]
    refine ⟨hconc.1,?_⟩
    intro x hx y hy a b ha hb hab
    have hz : 0 < m (a • x + b • y) := hconc.1 hx hy ha hb hab
    change 0 < m x at hx
    change 0 < m y at hy
    have hh := hconc.2 hx hy ha hb hab
    dsimp only
    rw [hm,hm,hm,Real.log_mul hc.ne' hx.ne', Real.log_mul hc.ne' hy.ne',
      Real.log_mul hc.ne' hz.ne']
    simp only [smul_eq_mul] at hh ⊢
    linarith only [hh, congrArg (fun z => z * Real.log (4*p)) hab]

end PeakProof
end Diagonal
