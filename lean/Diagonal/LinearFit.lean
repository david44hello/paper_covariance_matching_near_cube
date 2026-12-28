-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearDeduction
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Two further outputs of Lemma 7.1. The main proof can work directly
with the unnormalized error and the integrated score. -/

lemma normalization_loss {f p : Density n} (hf : IsLaw f) (hp : Good p) :
    L1 (fun x => f x - normalized p x) ≤
      2 * (mass (excess f p) + mass (excess p f)) := by
  have hh : L1 (fun x => f x - p x) = mass (excess f p) + mass (excess p f) :=
    diff_excess hf.integrable hp.int
  have hm : |1 - mass p| ≤ L1 (fun x => f x - p x) := by
    unfold mass L1
    rw [← hf.mass, ← integral_sub hf.integrable hp.int]
    exact abs_integral_le_integral_abs
  have ht : L1 (fun x => p x - normalized p x) = |1 - mass p| := by
    have he (x : V n) : |p x - normalized p x| = |mass p - 1| * normalized p x := by
      have h : p x - normalized p x = (mass p - 1) * normalized p x := by
        rw [hp.expand x]; ring
      rw [h, abs_mul, abs_of_nonneg (hp.law.nonneg x)]
    unfold L1
    simp_rw [he, integral_const_mul, hp.law.mass, mul_one, abs_sub_comm (mass p)]
  have he : (fun x => f x - normalized p x) =
      fun x => f x - p x + (p x - normalized p x) := by ext; ring
  rw [he]
  exact (L1_add (hf.integrable.sub' hp.int) (hp.int.sub' hp.law.integrable)).trans (by linarith)

lemma omission_integrable {f p : Density n} (hf : IsLaw f) (hm : Measurable p) :
    Integrable (omission f p) levels := by
  have hs : MeasurableSet {z : ℝ × V n | z.1 * p z.2 ≤ f z.2} :=
    measurableSet_le (measurable_fst.mul (hm.comp measurable_snd))
      (hf.upper.measurable.comp measurable_snd)
  exact (((cube_isLaw n).integrable.comp_snd levels).indicator hs.compl).integral_prod_left

theorem omitted_integral [NeZero n] {K H E : ℝ} {f p : Density n} {h : ℝ → ℝ}
    (hf : IsLaw f) (hc : OnCube f) (hp : Good p) (hn : 0 ≤ p) (hm : Measurable p)
    (hw : 0 ≤ traceScore (excess f p)) (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K)
    (hi : Hellinger (1/2) H) (hH : 0 < H) (he : 0 ≤ E)
    (sl : ∀ t ∈ Ioc (0:ℝ) 1, SmallSlice K H E (omission f p t) p (level f p t)) :
    (∫ t, omission f p t ∂levels) ≤ 2 * H * (2 * Z f + (24 * K + 2) * E) := by
  apply charge_integral hf hc hp hn hm hw ht hs hK hi hH sl
    (omission_integrable hf hm) (by positivity)
  intro t h
  apply ((sl t h).omit hi hH ((sl t h).part.nonneg hs hK)).trans
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) (by positivity)

end Linear
end Diagonal
