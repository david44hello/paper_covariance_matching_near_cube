-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimCDF
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real

namespace Projection

lemma amgm {A B C a b u v : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hl : a*log A+b*log B ≤ log C) :
    exp (a*log u+b*log v) ≤ C*(a*(u/A)+b*(v/B)) := by
  let e := exp (a*log u+b*log v)
  have he : 0 < e := exp_pos _
  have h₁ := log_le_sub_one_of_pos (show 0 < C*(u/A)/e by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < C*(v/B)/e by positivity)
  rw [log_div (by positivity) he.ne',log_mul hC.ne' (by positivity),log_div hu.ne' hA.ne'] at h₁
  rw [log_div (by positivity) he.ne',log_mul hC.ne' (by positivity),log_div hv.ne' hB.ne'] at h₂
  have hlog : log e = a*log u+b*log v := log_exp _
  have hh : 1 ≤ a*(C*(u/A)/e)+b*(C*(v/B)/e) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,hl,hab,
      congrArg (fun x => x * log C) hab,congrArg (fun x => x * log e) hab,hlog]
  rw [← mul_div_assoc a _ e,← mul_div_assoc b _ e,← add_div,le_div_iff₀ he] at hh
  change e ≤ _
  linarith only [hh]

variable {f g h : ℝ → ℝ} {a b : ℝ}

lemma chord_core (hab : a+b=1)
    (hc : ∀ x y, 0 < f x → 0 < g y → 0 < h (a*x+b*y))
    {x y : ℝ} (hx : x ∈ core f) (hy : y ∈ core g) :
    a*x+b*y ∈ core h := by
  let z := a*x+b*y
  have h₁ : ContinuousAt (fun w => x+(w-z)) z := by fun_prop
  have h₂ : ContinuousAt (fun w => y+(w-z)) z := by fun_prop
  have h₃ : ∀ᶠ w in 𝓝 z, 0 < f (x+(w-z)) := by
    exact h₁.preimage_mem_nhds (show {v | 0 < f v} ∈ 𝓝 (x+(z-z)) by
      simpa using mem_interior_iff_mem_nhds.mp hx)
  have h₄ : ∀ᶠ w in 𝓝 z, 0 < g (y+(w-z)) := by
    exact h₂.preimage_mem_nhds (show {v | 0 < g v} ∈ 𝓝 (y+(z-z)) by
      simpa using mem_interior_iff_mem_nhds.mp hy)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h₃,h₄] with w hw hw'
  have hm := hc _ _ hw hw'
  rw [show a * (x + (w - z)) + b * (y + (w - z)) = w by
    calc
      _ = z + (a+b)*(w-z) := by unfold z; ring
      _ = w := by rw [hab]; ring] at hm
  exact hm

lemma mass_lower {c : ℝ} (hh : Slice h) (hc : 0 < c) (Z : ℝ → ℝ) (D : ℝ → ℝ)
    (hd : ∀ u ∈ Ioo (0:ℝ) 1,
      Z u ∈ I ∧ HasDerivAt (fun v => F h (Z v)) (D u) u ∧ c ≤ D u) :
    c ≤ mass h := by
  by_contra! hlt
  let r := (c-mass h)/(4*c)
  have hr : 0 < r := div_pos (sub_pos.mpr hlt) (by positivity)
  have hn : 0 ≤ mass h := integral_nonneg hh.nn
  have he : r * (4*c) = c - mass h := div_mul_cancel₀ _ (by positivity)
  have hr' : r < 1-r := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [hc,he,hn]
  have hs : Icc r (1-r) ⊆ Ioo (0:ℝ) 1 :=
    fun _ hu => ⟨hr.trans_le hu.1,hu.2.trans_lt (by linarith)⟩
  have hcont : ContinuousOn (fun v => F h (Z v)) (Icc r (1-r)) :=
    fun u hu => (hd u (hs hu)).2.1.continuousAt.continuousWithinAt
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope _ D hr' hcont
    (fun u hu => (hd u (hs (Ioo_subset_Icc_self hu))).2.1)
  have hdv := (hd v (hs (Ioo_subset_Icc_self hv))).2.2
  rw [hv',le_div_iff₀ (sub_pos.mpr hr')] at hdv
  have h₁ := hh.mono (hd r (hs (left_mem_Icc.mpr hr'.le))).1.1
  have h₂ := hh.mono (hd (1-r) (hs (right_mem_Icc.mpr hr'.le))).1.2
  rw [show F h (-1) = 0 by simp [F]] at h₁
  rw [hh.total] at h₂
  linarith only [h₁,h₂,hdv,he,hlt]

/-- Prékopa-Leindler for three log-concave sections. The quantile chord
has enough speed to cover the geometric mean of the masses. -/
lemma interpolate (hf : Slice f) (hg : Slice g) (hh : Slice h)
    (hp : 0 < mass f) (hq : 0 < mass g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hl : ∀ x y, 0 < f x → 0 < g y →
      0 < h (a*x+b*y) ∧ a*log (f x)+b*log (g y) ≤ log (h (a*x+b*y))) :
    exp (a*log (mass f)+b*log (mass g)) ≤ mass h := by
  obtain ⟨X,hX⟩ := hf.quantile hp
  obtain ⟨Y,hY⟩ := hg.quantile hq
  let Z : ℝ → ℝ := fun u => a * X u + b * Y u
  let D : ℝ → ℝ := fun u => h (Z u) * (a * (mass f / f (X u)) + b * (mass g / g (Y u)))
  apply mass_lower hh (exp_pos _) Z D
  intro u hu
  obtain ⟨hx,hx',hx''⟩ := hX u hu
  obtain ⟨hy,hy',hy''⟩ := hY u hu
  have h₁ : 0 < f (X u) := interior_subset hx
  have h₂ : 0 < g (Y u) := interior_subset hy
  have hz : Z u ∈ core h := chord_core hab (fun x y hf' hg' => (hl x y hf' hg').1) hx hy
  have hd : HasDerivAt Z (a*(mass f / f (X u)) + b*(mass g / g (Y u))) u :=
    (hx''.const_mul a).add (hy''.const_mul b)
  obtain ⟨hz',hz''⟩ := hl (X u) (Y u) h₁ h₂
  exact ⟨(convex_Icc _ _ ) hx' hy' ha hb hab, (hh.hasDeriv hz).comp u hd,
    amgm h₁ h₂ hz' hp hq ha hb hab hz''⟩

end Projection
end Diagonal.OneDim
