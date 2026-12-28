-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Basic
public import Diagonal.LinearLayers
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! The first part of §8. Work with the *unnormalized* retained density
r = P 1_A. Then mass r = M q, and we can integrate the resulting estimate
without dividing a level integral by q. -/

def normalized (p : Density n) : Density n := fun x => p x / mass p
def cost (p : Density n) : ℝ := mass p * Z (normalized p)

structure Good (p : Density n) : Prop where
  lower : 1/2 ≤ mass p
  upper : mass p ≤ 2
  law : IsLaw (normalized p)
  off : OnCube (normalized p)
  pair : Pair (normalized p) (1/2)

def moment (g p : Density n) := ∫ x, g x * p x
def test (h : ℝ → ℝ) (u x : V n) := dot u (fun i => h (x i))

/-- Lemma 2.1 summed over the coordinates. -/
def Scalar (K : ℝ) : Prop := ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f →
  meanNorm f ^ 2 ≤ K * Z f

/-- Directional consequences of Lemma 5.1 at pair threshold 1/2,
using Z ≤ z ≤ C Z. The cube bound uses independence and oddness. -/
structure Tests (K : ℝ) (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  base : ∀ {n : ℕ} (u : V n), dot u u = 1 →
    moment (fun x => test h u x ^ 2) (cube n) ≤ K
  compare : ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f → Pair f (1/2) →
    K * Z f ≤ 1 → ∀ u : V n, dot u u = 1 →
      |moment (test h u) f - proj u f| ≤ K * Z f ∧
      |moment (fun x => test h u x ^ 2) f - moment (fun x => test h u x ^ 2) (cube n)| ≤ K * Z f

variable {p r f : Density n} {K : ℝ} {h : ℝ → ℝ}

lemma Good.pos (hp : Good p) : 0 < mass p := by linarith [hp.lower]

lemma Good.expand (hp : Good p) (x : V n) : p x = mass p * normalized p x := by
  rw [normalized, mul_div_cancel₀ _ hp.pos.ne']

lemma Good.moment (hp : Good p) (g : Density n) :
    moment g p = mass p * moment g (normalized p) := by
  unfold Linear.moment
  rw [← integral_const_mul]
  congr 1
  ext x
  rw [mul_left_comm, ← hp.expand]

lemma Good.project (hp : Good p) (u : V n) :
    proj u p = mass p * proj u (normalized p) := by
  have he (i : Fin n) : mean p i = mass p * mean (normalized p) i :=
    hp.moment (fun x => x i)
  simp only [proj, dot, he, Finset.mul_sum, mul_left_comm]

lemma Good.score (hp : Good p) :
    traceScore p = cost p - 3 * mass p * meanNorm (normalized p) ^ 2 := by
  have h' := hp.moment Linear.score
  unfold Linear.moment at h'
  rw [traceScore, h', score_law hp.law hp.off, cost]
  ring


lemma Scalar.nonneg (hs : Scalar K) (hK : 1 ≤ K) (hf : IsLaw f) (hc : OnCube f) :
    0 ≤ Z f := by
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hs hf hc)) (by linarith : 0 < K)

lemma Good.nonneg (hp : Good p) (hs : Scalar K) (hK : 1 ≤ K) : 0 ≤ cost p :=
  mul_nonneg hp.pos.le (hs.nonneg hK hp.law hp.off)

lemma Good.crude (hp : Good p) (hs : Scalar K) {u : V n} (hu : dot u u = 1) :
    |proj u p| ≤ 2 + K * cost p := by
  have he := dot_bound hu (mean (normalized p))
  rw [len_mean] at he
  rw [hp.project, abs_mul, abs_of_pos hp.pos]
  have hh : |proj u (normalized p)| ≤ 1 + K * Z (normalized p) := by
    apply he.trans
    nlinarith [hs hp.law hp.off, sq_nonneg (meanNorm (normalized p) - 1)]
  exact (mul_le_mul_of_nonneg_left hh hp.pos.le).trans (by unfold cost; linarith [hp.upper])

lemma continuous_int {g : Density n} (hg : Continuous g) (hp : Integrable p) (hc : OnCube p) :
    Integrable (fun x => g x * p x) := by
  obtain ⟨C, hC⟩ := (Q_body n).1.exists_bound_of_continuousOn hg.continuousOn
  refine (hp.norm.const_mul C).mono'
    (hg.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ Q n
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  · simp [hc x hx]

lemma Good.int (hp : Good p) : Integrable p :=
  Integrable.of_integral_ne_zero hp.pos.ne'

lemma Good.support (hp : Good p) : OnCube p := by
  intro x hx
  rw [hp.expand, hp.off x hx, mul_zero]

/-- Cauchy with the omitted mass, in the form 2|y| ≤ 1 + y². -/
lemma omitted_test (hp : Good p) (hr : Good r) (hrp : r ≤ p)
    {H : Density n} (hH : Continuous H) :
    2 * |moment H p - moment H r| ≤ mass p - mass r +
      (moment (fun x => H x ^ 2) p - moment (fun x => H x ^ 2) r) := by
  have hi := continuous_int hH hp.int hp.support
  have hj := continuous_int hH hr.int hr.support
  have hk := continuous_int (g := fun x => H x ^ 2) (hH.pow 2) hp.int hp.support
  have hl := continuous_int (g := fun x => H x ^ 2) (hH.pow 2) hr.int hr.support
  unfold moment mass
  rw [← integral_sub hi hj, ← integral_sub hp.int hr.int, ← integral_sub hk hl,
    ← integral_add (hp.int.sub' hr.int) (hk.sub' hl)]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num :
    (0:ℝ) ≤ 2)).trans ?_
  rw [← integral_const_mul]
  apply integral_mono ((hi.sub' hj).abs.const_mul _) ((hp.int.sub' hr.int).add (hk.sub' hl))
  intro x
  change 2 * |H x * p x - H x * r x| ≤ p x - r x + (H x ^ 2 * p x - H x ^ 2 * r x)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hrp x))]
  have h := mul_nonneg (sq_nonneg (|H x| - 1)) (sub_nonneg.mpr (hrp x))
  rw [sub_sq, sq_abs] at h
  linarith

lemma Tests.weighted (ht : Tests K h) (hp : Good p) (hz : K * Z (normalized p) ≤ 1)
    {u : V n} (hu : dot u u = 1) :
    |moment (test h u) p - proj u p| ≤ K * cost p ∧
    |moment (fun x => test h u x ^ 2) p -
      mass p * moment (fun x => test h u x ^ 2) (cube n)| ≤ K * cost p := by
  obtain ⟨h₁, h₂⟩ := ht.compare hp.law hp.off hp.pair hz _ hu
  rw [hp.moment, hp.project, hp.moment (fun x => test h u x ^ 2), ← mul_sub, ← mul_sub,
    abs_mul, abs_mul (mass p), abs_of_pos hp.pos, cost, mul_left_comm K]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hp.pos.le, mul_le_mul_of_nonneg_left h₂ hp.pos.le⟩


/-- The subtraction in §8. The right side is O(a + |v|² + z(g))
for a truncated tilt. This version works for any two ordered densities. -/
theorem missing_mean (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K)
    (hp : Good p) (hr : Good r) (hrp : r ≤ p) {u : V n} (hu : dot u u = 1) :
    |proj u p - proj u r| ≤ 10 * K * (mass p - mass r + cost p + cost r) := by
  have hd : 0 ≤ mass p - mass r := sub_nonneg.mpr (integral_mono hr.int hp.int hrp)
  have ha := hp.nonneg hs hK
  have hb := hr.nonneg hs hK
  have hK' : 0 < K := by linarith
  have hd' := mul_nonneg hK'.le hd
  have ha' := mul_nonneg hK'.le ha
  have hb' := mul_nonneg hK'.le hb
  by_cases hsmall : K * Z (normalized p) ≤ 1 ∧ K * Z (normalized r) ≤ 1
  · obtain ⟨h₁, h₂⟩ := ht.weighted hp hsmall.1 hu
    obtain ⟨h₃, h₄⟩ := ht.weighted hr hsmall.2 hu
    have hc : Continuous (test h u) := by
      have := ht.cont
      unfold test dot
      fun_prop
    have ho := omitted_test hp hr hrp hc
    have hbase := mul_le_mul_of_nonneg_left (ht.base _ hu) hd
    have hmass := mul_le_mul_of_nonneg_right hK hd
    rw [abs_le] at h₁ h₂ h₃ h₄
    have hv := abs_le.mp (show |moment (test h u) p - moment (test h u) r| ≤
        (mass p - mass r + (moment (fun x => test h u x ^ 2) p -
          moment (fun x => test h u x ^ 2) r)) / 2 by linarith)
    rw [abs_le]
    constructor <;> linarith
  · have hcost : 1/2 ≤ K * (cost p + cost r) := by
      push Not at hsmall
      by_cases h₁ : K * Z (normalized p) ≤ 1
      · have hv : 1/2 ≤ K * cost r := by
          unfold cost
          linarith [mul_le_mul_of_nonneg_left (hsmall h₁).le hr.pos.le, hr.lower]
        linarith
      · have hv : 1/2 ≤ K * cost p := by
          unfold cost
          linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h₁) hp.pos.le, hp.lower]
        linarith
    exact (abs_sub _ _).trans (by linarith [hp.crude hs hu, hr.crude hs hu])

end Linear
end Diagonal
