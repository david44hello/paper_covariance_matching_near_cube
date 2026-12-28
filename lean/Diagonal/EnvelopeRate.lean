-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBlocks
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {b : ℝ}

/-- The total nominal mass of the simultaneous cuts. -/
def rate (b : ℝ) (n : ℕ) := 2 * b / (Real.sqrt n * Real.log n)

theorem rate_pos (hb : 0 < b) : ∀ᶠ n in atTop, 0 < rate b n := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hn' : 0 < n := by omega
  unfold rate
  positivity

theorem rate_zero (b : ℝ) : Tendsto (rate b) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (hs.atTop_mul_atTop₀ hl)

theorem rate_transfer {a : ℕ → ℝ} (hb : 0 < b)
    (h : Tendsto (fun n => a n / rate b n) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
    Tendsto (fun n => scale n (a n)) atTop (𝓝 b) := by
  let r (n : ℕ) := a n / rate b n
  have hr : Tendsto r atTop (𝓝 1) := h
  have hpos := hr.eventually (lt_mem_nhds zero_lt_one)
  have he : ∀ᶠ n in atTop, a n = r n * rate b n :=
    (rate_pos hb).mono fun n hn => (div_mul_cancel₀ _ hn.ne').symm
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hcorr : Tendsto (fun n : ℕ => Real.log (r n * (2*b)) / Real.log n) atTop (𝓝 0) :=
    ((hr.mul_const _).log (by positivity)).div_atTop hl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [he, rate_pos hb, hpos] with n h₁ h₂ h₃
    rw [h₁]
    exact mul_pos h₃ h₂
  · simpa using (hr.mul (rate_zero b)).congr' (show (fun n => r n * rate b n) =ᶠ[atTop] a from he.mono fun _ h => h.symm)
  · have ht := (hr.mul_const (2*b)).mul (((hlog.const_add (1/2)).sub hcorr))
    rw [one_mul, add_zero, sub_zero, show 2*b*(1/2) = b by ring] at ht
    apply ht.congr'
    filter_upwards [he,hpos,eventually_gt_atTop 1] with n hen hrn hn
    have hp : 0 < n := by omega
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hs : 0 < Real.sqrt n := by positivity
    have ha : a n = r n * (2*b) / (Real.sqrt n * Real.log n) := by
      rw [hen, rate, ← mul_div_assoc]
    rw [scale, ha, one_div (r n * (2*b) / (Real.sqrt n * Real.log n)), Real.log_inv, Real.log_div (by positivity) (by positivity),
      Real.log_mul hs.ne' hln.ne', Real.log_sqrt (by positivity)]
    field_simp
    ring

end Envelope
end Diagonal

