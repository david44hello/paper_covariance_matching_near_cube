-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearContinuous
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-- For t above the contact value at zero the set of ties in Q
lies in the boundary of the convex strict superlevel set. -/
lemma contact_null {f : Density n} {t : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (h0 : 0 < f 0) (ht : start f < t) (v : V n) :
    ∀ᵐ x ∂volume, x ∈ Q n → f x ≠ tilt t v x := by
  let S := {x | 0 < excess f (tilt t v) x}
  have hS : Convex ℝ S := (excess_concave hf hc t v).1
  have hnull : (volume : Measure (V n)) (frontier S) = 0 := hS.addHaar_frontier volume
  have h0' : kernel t v 0 < f 0 := by
    have hm : -t < Real.log (f 0 * 2^n) := by unfold start at ht; linarith
    have he := Real.exp_lt_exp.mpr hm
    rw [Real.exp_log (by positivity)] at he
    simp only [kernel, factor, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 2 ^ n)).mpr he
  have ha : ∀ᵐ x ∂volume, x ∉ frontier S := by rw [ae_iff]; simpa using hnull
  filter_upwards [ha] with x hx
  intro hq he
  rw [tilt_box t v hq] at he
  have hpos : 0 < f x := he.symm ▸ kernel_pos t v x
  apply hx
  refine ⟨?_, fun h => ?_⟩
  · have hl : Tendsto (fun s : ℝ => (1-s) • x) (𝓝[>] 0) (𝓝 x) := by
      have hm : Continuous (fun s : ℝ => (1-s) • x) := by fun_prop
      simpa using (hm.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply mem_closure_of_tendsto hl
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with s hs hs'
    change 0 < s at hs
    have hh := sub_nonneg.mpr hs'.le
    have hab : 1 - s + s = 1 := sub_add_cancel _ _
    have h1 := hf.concave.2 hpos h0 hh hs.le hab
    have h2 : 0 < f ((1-s) • x + s • (0:V n)) := hf.concave.1 hpos h0 hh hs.le hab
    have h3 := kernel_affine t v x 0 hab
    have h4 := mul_lt_mul_of_pos_left (Real.log_lt_log (kernel_pos t v 0) h0') hs
    simp only [smul_zero, add_zero, smul_eq_mul] at h1 h2 h3
    rw [he] at h1
    change 0 < excess f (tilt t v) ((1-s) • x)
    rw [excess_kernel hc]
    apply lt_max_of_lt_left
    apply sub_pos.mpr
    apply (Real.log_lt_log_iff (kernel_pos _ _ _) h2).mp
    linarith
  · have hh : 0 < excess f (tilt t v) x := interior_subset h
    rw [excess_kernel hc, he, sub_self, max_self] at hh
    exact lt_irrefl _ hh


/-- Residual geometric and variational existence statements. The first
slope supports the logarithm of the relative density at the origin.
The second family need only be a continuous choice of minimizers. -/
def MinimizerExistence : Prop :=
  ∀ {n : ℕ} [NeZero n] {f : Density n}, IsLaw f → OnCube f →
    0 < f 0 → L1 (fun x => f x - cube n x) ≤ 1/4 →
    (∃ v, ∀ x, f x ≤ kernel (start f) v x) ∧
    ∃ Vt : ℝ → V n, ContinuousOn Vt (Ioi (start f)) ∧
      ∀ t, start f < t → ∀ v, objective f t (Vt t) ≤ objective f t v

lemma minimizers_to_path (h : MinimizerExistence) : SlopeExistence := by
  intro n hn f hf hc h0 hl
  obtain ⟨hs,Vt,hv,hm⟩ := h hf hc h0 hl
  exact ⟨Vt,hs,hv,hm,fun t ht => contact_null hf hc h0 ht (Vt t)⟩

end Linear
end Diagonal
