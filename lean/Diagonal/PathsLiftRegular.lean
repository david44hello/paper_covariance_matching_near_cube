-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftApprox
public import Diagonal.PathsOp
public import Diagonal.OneDimProjection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable {i : Fin (n+1)} {t A q : ℝ}

theorem potential_convex (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) :
    ConvexOn ℝ {t | 0 < marginal f i t} (potential f i) := by
  have h := (OneDim.marginal_law_cube hf ho i).lc
  refine ⟨h.1,?_⟩
  intro x hx y hy p q hp hq hpq
  have h1 := h.2 hx hy hp hq hpq
  have hx' : 0 < marginal f i x := hx
  have hy' : 0 < marginal f i y := hy
  have hz : 0 < marginal f i (p • x + q • y) := h.1 hx hy hp hq hpq
  unfold potential
  rw [Real.log_mul (by norm_num) hz.ne',Real.log_mul (by norm_num) hx'.ne',
    Real.log_mul (by norm_num) hy'.ne']
  simp only [smul_eq_mul] at *
  linarith only [h1,congrArg (fun z : ℝ => z * Real.log 2) hpq]

theorem marginal_cont (hf : IsLaw f) (ho : OnCube f)
    (ht : t ∈ interior {x | 0 < marginal f i x}) : ContinuousAt (marginal f i) t := by
  have h := (potential_convex hf ho i).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds ht)
  have he : Real.exp (-potential f i t) / 2 = marginal f i t := by
    rw [potential,neg_neg,Real.exp_log (mul_pos (by norm_num) (interior_subset ht))]
    ring
  change Tendsto _ _ _
  conv_rhs => rw [← he]
  refine ((h.neg.rexp).div_const 2).congr' ?_
  filter_upwards [isOpen_interior.mem_nhds ht] with x hx
  have hp : 0 < marginal f i x := interior_subset hx
  change Real.exp (-(potential f i x))/2 = _
  rw [potential,neg_neg,Real.exp_log (by positivity)]
  ring

theorem marginal_wide (E : Expansion (marginal f i) A q) (hd : A*q ≤ 1/1024) :
    wide (A*q) ⊆ {x | 0 < marginal f i x} := by
  intro x hx
  change |x| < 1-8*(A*q) at hx
  have h := E.core (by norm_num : (0:ℝ)<1/2) (by norm_num) (by linarith)
    (show |x| < 1-4*A/(1/2)*q by linarith)
  change 0 < marginal f i x
  linarith

theorem wide_convex (hf : IsLaw f) (ho : OnCube f) (E : Expansion (marginal f i) A q)
    (hd : A*q ≤ 1/1024) : ConvexOn ℝ (wide (A*q)) (potential f i) := by
  apply (potential_convex hf ho i).subset (marginal_wide E hd)
  have he : wide (A*q) = Ioo (-(1-8*(A*q))) (1-8*(A*q)) := by ext; simp [wide,abs_lt]
  rw [he]
  exact convex_Ioo _ _

theorem curvature_zero {I : Set ℝ} {V : ℝ → ℝ} (h : ConvexOn ℝ I V)
    (ho : IsOpen I) (h0 : ∀ t ∈ I, V t = 0) : ∃ g, Curvature I V g := by
  have hd {x} (hx : x ∈ I) : derivWithin V (Ioi x) x = 0 := by
    have he : V =ᶠ[𝓝 x] (fun _ => 0) := (ho.eventually_mem hx).mono h0
    erw [(he.filter_mono nhdsWithin_le_nhds).derivWithin_eq (h0 x hx),derivWithin_const]
    rfl
  let μ : Measure ℝ := 0
  refine ⟨fun t => (μ.rnDeriv volume t).toReal,h,(μ.measurable_rnDeriv _).ennreal_toReal,
    μ,inferInstance,?_,Eventually.of_forall fun _ => rfl⟩
  intro x hx y hy _
  simp [μ,hd hx,hd hy]

/-- At zero deficit the available core can fill the entire positive
interval. In this case the marginal potential actually vanishes there. -/
theorem core_curvature (hf : IsLaw f) (ho : OnCube f) (E : Expansion (marginal f i) A q)
    (hd : A*q ≤ 1/1024) : ∃ g, Curvature (core (A*q)) (potential f i) g := by
  have h := wide_convex hf ho E hd
  rcases ((abs_nonneg _).trans E.height).eq_or_lt with hz|hz
  · have he : core (A*q) = wide (A*q) := by ext; simp [core,wide,← hz]
    rw [he]
    refine curvature_zero h (isOpen_lt continuous_abs continuous_const) ?_
    intro x hx
    have hx' : |x| < 1 := by simpa [wide,← hz] using hx
    have hh : E.h = 0 := abs_nonpos_iff.mp (E.height.trans hz.ge)
    have hs : E.slope = 0 := by nlinarith [E.tilt]
    have hu : E.u x = 0 := by
      obtain ⟨h0,_,h1⟩ := E.bounds x hx'
      exact le_antisymm (nonpos_of_mul_nonpos_left (h1.trans hz.ge) (by linarith)) h0
    simp [potential,E.formula x hx',hh,hs,hu]
  have he : core (A*q) = Ioo (-(1-64*(A*q))) (1-64*(A*q)) := by ext; simp [core,abs_lt]
  rw [he]
  apply curvature_exists h (by linarith)
  intro t ht
  apply wide_interior
  change |t| < 1-8*(A*q)
  exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

end Diagonal.Paths.Lifting
