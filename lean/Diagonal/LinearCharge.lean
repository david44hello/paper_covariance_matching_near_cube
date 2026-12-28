-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearTests
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Reorder §§7–8 slightly. Apply the missing-mean estimate *before*
charging the levels. Multiplying it by the small norm of the conditional
mean absorbs its linear cost. This avoids the fourth-moment estimate on
omitted sets in §7. -/

/-- Theorem 1.3 with the parameter displayed. -/
def Hellinger (ρ H : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {f : Density n}, IsLaw f → OnCube f → Pair f ρ → J f ≤ H * Z f

def slopeC (K H : ℝ) := 10 * K * (4 * H + 2)

variable {K H E a : ℝ} {h : ℝ → ℝ} {p r : Density n}

lemma slope_pos (hK : 1 ≤ K) (hH : 0 < H) : 0 < slopeC K H := by
  have : 0 < K := by linarith
  unfold slopeC
  positivity

structure SmallSlice (K H E a : ℝ) (p r : Density n) : Prop where
  full : Good p
  part : Good r
  order : r ≤ p
  tilt : cost p ≤ E
  omitted : mass p - mass r ≤ 2 * a + E
  hell : a ≤ J (normalized r)
  small : slopeC K H * meanNorm (normalized r) ≤ 1/24

variable [NeZero n]

lemma SmallSlice.omit (hi : Hellinger (1/2) H) (hH : 0 < H) (s : SmallSlice K H E a p r)
    (hc : 0 ≤ cost r) : a ≤ 2 * H * cost r := by
  have hz := hi s.part.law s.part.off s.part.pair
  have hr : 0 ≤ Z (normalized r) := nonneg_of_mul_nonneg_right hc s.part.pos
  apply (s.hell.trans hz).trans
  unfold cost
  linarith [mul_le_mul_of_nonneg_right s.part.lower (mul_nonneg hH.le hr)]

lemma SmallSlice.project (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K)
    (hi : Hellinger (1/2) H) (hH : 0 < H) (s : SmallSlice K H E a p r)
    {u : V n} (hu : dot u u = 1) :
    |proj u p - proj u r| ≤ slopeC K H * (cost r + E) := by
  have h0 := s.part.nonneg hs hK
  have hE := (s.full.nonneg hs hK).trans s.tilt
  apply (missing_mean ht hs hK s.full s.part s.order hu).trans
  unfold slopeC
  rw [mul_assoc (10 * K)]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 10 * K)
  linarith [s.omit hi hH h0, s.omitted, s.tilt, mul_nonneg hH.le hE]


lemma SmallSlice.mean (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K)
    (hi : Hellinger (1/2) H) (hH : 0 < H) (s : SmallSlice K H E a p r) :
    mass r * meanNorm (normalized r) ≤
      mass p * meanNorm (normalized p) + slopeC K H * (cost r + E) := by
  have h0 := s.part.nonneg hs hK
  have hE := (s.full.nonneg hs hK).trans s.tilt
  have hP := s.full.pos
  have hR := s.part.pos
  have hb := slope_pos hK hH
  have hm : 0 ≤ meanNorm (normalized p) := Real.sqrt_nonneg _
  rw [← len_mean, ← le_div_iff₀' hR]
  apply len_le_of_unit _ (by positivity)
  intro u hu
  rw [le_div_iff₀' hR, ← abs_of_pos hR, ← abs_mul]
  change |mass r * proj u (normalized r)| ≤ _
  rw [← s.part.project]
  have h1 := s.project ht hs hK hi hH hu
  have h2 : |proj u p| ≤ mass p * meanNorm (normalized p) := by
    rw [s.full.project, abs_mul, abs_of_pos hP, ← len_mean]
    exact mul_le_mul_of_nonneg_left (dot_bound hu _) hP.le
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The level inequality of §7 in a form that pays simultaneously
for the omitted mass, first moment, and the weighted trace deficit. -/
theorem SmallSlice.charge (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K)
    (hi : Hellinger (1/2) H) (hH : 0 < H) (s : SmallSlice K H E a p r) :
    cost r + E ≤ 2 * traceScore r + (24 * K + 2) * E := by
  have hS := add_nonneg (s.part.nonneg hs hK) ((s.full.nonneg hs hK).trans s.tilt)
  have hm : 0 ≤ meanNorm (normalized r) := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (s.mean ht hs hK hi hH) hm
  have h2 := mul_le_mul_of_nonneg_right s.small hS
  have h3 : (mass p * meanNorm (normalized p)) ^ 2 ≤ 2 * K * E := by
    have h3a : mass p * meanNorm (normalized p) ^ 2 ≤ K * E := by
      have hv := mul_le_mul_of_nonneg_left (hs s.full.law s.full.off) s.full.pos.le
      have hv' := mul_le_mul_of_nonneg_left s.tilt (show 0 ≤ K by linarith)
      unfold cost at hv'
      linarith
    linarith [mul_le_mul_of_nonneg_right s.full.upper
      (mul_nonneg s.full.pos.le (sq_nonneg (meanNorm (normalized p))))]
  have h4 := sq_nonneg (meanNorm (normalized r) / 2 - mass p * meanNorm (normalized p))
  have h5 := mul_le_mul_of_nonneg_right s.part.lower (sq_nonneg (meanNorm (normalized r)))
  rw [s.part.score]
  linarith [s.part.nonneg hs hK, (s.full.nonneg hs hK).trans s.tilt]

lemma SmallSlice.mass_loss (hi : Hellinger (1/2) H) (hH : 0 < H) (s : SmallSlice K H E a p r)
    (hc : 0 ≤ cost r) (he : 0 ≤ E) : mass p - mass r ≤ (4 * H + 1) * (cost r + E) := by
  linarith [s.omitted, s.omit hi hH hc, mul_nonneg hH.le he]


theorem charge_integral {f p : Density n}
    (hf : IsLaw f) (hc : OnCube f) (hp : Good p) (hn : 0 ≤ p) (hm : Measurable p)
    (hw : 0 ≤ traceScore (excess f p)) (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K)
    (hi : Hellinger (1/2) H) (hH : 0 < H) {b : ℝ → ℝ}
    (sl : ∀ t ∈ Ioc (0:ℝ) 1, SmallSlice K H E (b t) p (level f p t))
    {φ : ℝ → ℝ} (hφ : Integrable φ levels) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ t ∈ Ioc (0:ℝ) 1, φ t ≤ L * (cost (level f p t) + E)) :
    (∫ t, φ t ∂levels) ≤ L * (2 * Z f + (24 * K + 2) * E) := by
  obtain ⟨hj, hj'⟩ := layers_score hf hc hn hm hp.int hp.support hw
  have hk : Integrable (fun t => 2 * traceScore (level f p t) + (24 * K + 2) * E)
      levels := (hj.const_mul _).add (integrable_const _)
  refine (integral_mono_ae hφ (hk.const_mul L) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht'
    exact (hbound t ht').trans
      (mul_le_mul_of_nonneg_left ((sl t ht').charge ht hs hK hi hH) hL)
  · rw [integral_const_mul, integral_add (hj.const_mul _) (integrable_const _),
      integral_const_mul, levels_const]
    exact mul_le_mul_of_nonneg_left (by linarith) hL

end Linear
end Diagonal
