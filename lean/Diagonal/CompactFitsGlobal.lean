-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsLocal
public import Diagonal.CompactFitsRegression
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {r s J : ℝ}

theorem norm_limit {i : Fin (n+1)} (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (hb : ∀ r : ℝ, 1/2 ≤ r → r < 1 → (∫ x in Icc (-r) r, errorMass f h i x) ≤ J) :
    (∫ x, errorMass f h i x) ≤ J := by
  have hi := (mass_formula hf ho hh i).1
  let g := errorMass f h i
  let w := fun r : ℝ => (Icc (-r) r).indicator g
  have hl : Tendsto (fun r => ∫ x, w r x) (𝓝[<] (1:ℝ)) (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (.of_forall fun r => (hi.indicator measurableSet_Icc).aestronglyMeasurable)
      (.of_forall fun r => .of_forall fun x => ?_) hi.norm ?_
    · unfold w
      by_cases hx : x ∈ Icc (-r) r <;> simp [hx]
    filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with x hx1 hx2
    apply tendsto_const_nhds.congr'
    by_cases hx : |x| ≤ 1
    · have hx' : |x| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hx).1 hx2.symm,
        lt_of_le_of_ne (abs_le.mp hx).2 hx1⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx')] with r hr
      exact (indicator_of_mem (abs_le.mp (show |x| < r from hr).le) g).symm
    have hz : marginal f i x = 0 := (marginal_nonneg hf _ _).eq_or_lt.resolve_right
      (fun h => hx (support_marg ho h)) |>.symm
    have hg : g x = 0 := by simp [g,errorMass,hz]
    filter_upwards with r
    simp [w,indicator,hg]
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))] with r hr hr'
  unfold w g
  rw [integral_indicator measurableSet_Icc]
  exact hb r (show 1/2 < r from hr').le hr

theorem convex_potential (hf : IsLaw f) (ho : OnCube f)
    (hl : ∀ x ∈ unit, 0 < marginal f i x) :
    ConvexOn ℝ unit (potential f i) := by
  have h := (OneDim.marginal_law_cube hf ho i).lc
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := h.2 (hl _ hx) (hl _ hy) ha hb hab
  have hz : a • x + b • y ∈ unit := (convex_Ioo _ _) hx hy ha hb hab
  simp only [potential,Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (hl _ hx).ne',
    Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (hl _ hy).ne',
    Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (hl _ hz).ne']
  simp only [smul_eq_mul] at h1 ⊢
  linarith only [h1,congrArg (fun x => x * Real.log 2) hab]

theorem local_cmp {U : ℝ → ℝ} {Z : ℝ}
    (hK : 0 ≤ K) (D : Family f i r R K h)
    (p : Shape (potential f i) d δ) (hr0 : 1/2 ≤ r) (hr : r < 1)
    (hcv : ConvexOn ℝ unit (potential f i)) (hz : 0 ≤ Z)
    (hf : IsLaw f) (ho : OnCube f) (hu : BoundedTest U J)
    (hm : ∀ x ∈ unit, marginal f i x ≤ 1)
    (he : ∀ x ∈ Icc (-r) r,
      N (remainder (curve f i U) x)^2 ≤ 500000 * chordCost H C R K *
        (δ*(d+p.U x) + distance D.S.g 0 x ^ 4 + Z)) :
    (∫ x in Icc (-r) r, errorMass f U i x) ≤ rowCost H C R K * (δ*d+Z) := by
  have hx := (lin_nn hK).trans (chord_ge H C R K)
  obtain ⟨hi,hg⟩ := integral_cost p D.S.curve D.sub (by linarith) hr hcv hz
  refine (setIntegral_mono_on (mass_formula hf ho hu i).1.integrableOn
    (Integrable.const_mul hi (500000*chordCost H C R K)) measurableSet_Icc ?_).trans ?_
  · intro t ht
    have ht' : t ∈ unit := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) (hm t ht')).trans (he t ht)
  rw [integral_const_mul, rowCost, mul_assoc _ 5000000]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem mass_bound (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hR : 1 ≤ R) (hK : 0 ≤ K)
    (hd : ∀ r : ℝ, 1/2 ≤ r → r < 1 → Nonempty (Family f i r R K h))
    (p : Shape (potential f i) d δ)
    (hm : ∀ x ∈ unit, 0 < marginal f i x ∧ marginal f i x ≤ 1)
    (hh : BoundedTest h J) (hH : 0 ≤ H) (ht : Taylor h H) :
    (∫ x, errorMass f id i x) ≤ rowCost H C R K * (δ*d) ∧
    (∫ x, errorMass f h i x) ≤ rowCost H C R K * (δ*d + (N (tiltRow f id i)^2)^2) := by
  have hcv := convex_potential hf ho (i := i) (fun x hx => (hm _ hx).1)
  constructor
  · apply norm_limit hf ho id_test
    intro r hr0 hr
    obtain ⟨D⟩ := hd r hr0 hr
    have hz := p.pos
    have hz' := p.d0
    rw [← add_zero (δ*d)]
    apply local_cmp hK D p hr0 hr hcv le_rfl hf ho id_test (fun x hx => (hm _ hx).2)
    intro x hx
    refine (linear_remainder hc hf ho hR hK D p hr0 hr hx).trans ?_
    have h1 := p.nn x
    rw [mul_assoc (linCost K)]
    have h2 : linCost K ≤ 500000*chordCost H C R K := by
      linarith only [lin_nn hK,chord_ge H C R K]
    exact mul_le_mul h2 (by linarith [show 0 ≤ distance D.S.g 0 x ^ 4 by positivity])
      (by positivity) ((lin_nn hK).trans h2)
  · apply norm_limit hf ho hh
    intro r hr0 hr
    obtain ⟨D⟩ := hd r hr0 hr
    exact local_cmp hK D p hr0 hr hcv (sq_nonneg _) hf ho hh (fun x hx => (hm _ hx).2)
      (fun _ hx => nonlinear_remainder hc hf ho hR hK D p hr0 hr hcv hx hh.cont hH ht)

end Diagonal.CompactFits

