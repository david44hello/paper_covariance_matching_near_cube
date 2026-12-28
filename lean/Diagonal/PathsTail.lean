-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsGlobal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

/-- Midpoint Prékopa-Leindler applied to three parallel sections, with
continuous nonnegative multipliers. No transport or moment hypothesis. -/
def Prekopa : Prop :=
  ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → ∀ (i : Fin (m+1))
    (s t : ℝ) (A B C : Density m), Continuous A → Continuous B → Continuous C →
    (∀ x, 0 ≤ A x) → (∀ x, 0 ≤ B x) → (∀ x, 0 ≤ C x) →
    (∀ x y, A x * B y ≤ C (fun j => (x j + y j)/2) ^ 2) →
    (∫ y, A y * sectionAt f i s y) * (∫ y, B y * sectionAt f i t y) ≤
      (∫ y, C y * sectionAt f i ((s+t)/2) y) ^ 2

theorem exp_mid (v x y : V n) :
    Real.exp (L v (fun j => (x j + y j)/2)) ^ 2 = Real.exp (L v x) * Real.exp (L v y) := by
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [L,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The gap between two caps whose ratio is fixed is itself
log-concave jointly in the argument and the log scale. -/
def inc (q p x : ℝ) : ℝ := cap (q*p) x - cap p x

theorem inc_eq {q p : ℝ} (hq : 1 ≤ q) (hp : 0 < p) (x : ℝ) :
    inc q p x = (q-1)*p*Real.exp x^2 / ((q*p+Real.exp x)*(p+Real.exp x)) := by
  have hq' : 0 < q := by linarith
  unfold inc cap
  field_simp
  ring

theorem inc_nn {q p : ℝ} (hq : 1 ≤ q) (hp : 0 < p) (x : ℝ) : 0 ≤ inc q p x := by
  rw [inc_eq hq hp]
  have := sub_nonneg.mpr hq
  positivity

theorem inc_cont {q p : ℝ} (hq : 1 ≤ q) (hp : 0 < p) : Continuous (inc q p) :=
  (cap_test (show 0 < q*p from mul_pos (by linarith) hp)).1.sub (cap_test hp).1

private theorem product_mid {a b c x y z : ℝ} (hab : a*b = c^2) (hxy : x*y = z^2)
    (ha : 0 < a) (hx : 0 < x) :
    (c+z)^2 ≤ (a+x)*(b+y) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hx)
  linarith only [sq_nonneg (a*z-x*c),congrArg (fun r => a*x*r) hab,
    congrArg (fun r => a*x*r) hxy,congrArg (fun r => x^2*r) hab,
    congrArg (fun r => a^2*r) hxy]

theorem inc_mid {q p r s x y z : ℝ} (hq : 1 ≤ q) (hp : 0 < p) (hr : 0 < r)
    (hs : 0 < s) (hpr : p*r = s^2) (he : Real.exp x * Real.exp y = Real.exp z ^ 2) :
    inc q p x * inc q r y ≤ inc q s z ^ 2 := by
  have hq' : 0 < q := by linarith
  have hqpr : q*p*(q*r) = (q*s)^2 := by rw [mul_mul_mul_comm,hpr,mul_pow,sq q]
  have h1 := product_mid hpr he hp (Real.exp_pos _)
  have h2 := product_mid hqpr he (mul_pos hq' hp) (Real.exp_pos _)
  rw [inc_eq hq hp,inc_eq hq hr,inc_eq hq hs,div_pow, div_mul_div_comm]
  have h3 : (q-1)*p*Real.exp x^2 * ((q-1)*r*Real.exp y^2) =
      ((q-1)*s*Real.exp z^2)^2 := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm (q-1),hpr,← mul_pow,he]
    ring
  rw [h3]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [mul_pow,mul_mul_mul_comm]
  exact mul_le_mul h2 h1 (sq_nonneg _) (by positivity)

variable {f : Density (n+1)} {i : Fin (n+1)} {t : ℝ}

theorem section_int (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (t : ℝ)
    {W : Density n} (hW : Continuous W) : Integrable (fun y => W y * sectionAt f i t y) := by
  have h1 : UpperSemicontinuous (sectionAt f i t) := by
    apply hf.upper.comp (g := fun y : V n => i.insertNth t y)
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨continuous_const,fun j => continuous_apply j⟩
  obtain ⟨w,_,hp⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (Q n).Nonempty from ⟨0,fun _ => by simp⟩) (Q_body n).1
    (h1.upperSemicontinuousOn _)
  obtain ⟨u,_,hu⟩ := (Q_body n).1.exists_isMaxOn
    (show (Q n).Nonempty from ⟨0,fun _ => by simp⟩) hW.abs.continuousOn
  have hQ := (Q_body n).1.measurableSet
  have hi : Integrable ((Q n).indicator (fun _ => |W u| * sectionAt f i t w)) :=
    (integrableOn_const (Q_body n).1.measure_lt_top.ne).integrable_indicator hQ
  refine hi.mono' (hW.aestronglyMeasurable.mul h1.measurable.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Q n
  · rw [indicator_of_mem hy, Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0 ≤ sectionAt f i t y from hf.nonneg _)]
    exact mul_le_mul (hu hy) (hp hy) (hf.nonneg _) (abs_nonneg _)
  have hz : sectionAt f i t y = 0 := ho _ (fun h => hy (fun j => by simpa using h (i.succAbove j)))
  simp [hz,hy]

theorem profile_sub (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (t : ℝ)
    (v : V n) {p q : ℝ} (hq : 1 ≤ q) (hp : 0 < p) :
    profile f i v (inc q p) t = profile f i v (cap (q*p)) t - profile f i v (cap p) t := by
  have hq' : 0 < q := by linarith
  have h1 := (cap_test (mul_pos hq' hp)).1
  have h2 := (cap_test hp).1
  unfold profile inc
  simp only [sub_mul]
  exact integral_sub (section_int hf ho i t (by unfold L; fun_prop))
    (section_int hf ho i t (by unfold L; fun_prop))

theorem gap_mid (hP : Prekopa) (hf : IsLaw f) (ho : OnCube f)
    (i : Fin (n+1)) (t : ℝ) (v : V n) {q p : ℝ} (hq : 1 ≤ q) (hp : 0 < p) :
    profile f i v (inc q p) t * profile f i v (inc q (q*(q*p))) t ≤
      profile f i v (inc q (q*p)) t ^ 2 := by
  have hq' : 0 < q := by linarith
  have h1 := mul_pos hq' hp
  have h2 := mul_pos hq' h1
  have hc (p : ℝ) (h : 0 < p) : Continuous (fun y => inc q p (L v y)) :=
    (inc_cont hq h).comp (by unfold L; fun_prop : Continuous (L v))
  have hh := hP f hf ho i t t _ _ _ (hc _ hp) (hc _ h2) (hc _ h1)
    (fun _ => inc_nn hq hp _) (fun _ => inc_nn hq h2 _) (fun _ => inc_nn hq h1 _)
    (fun x y => inc_mid hq hp h2 h1 (by ring) (exp_mid v x y).symm)
  rwa [show (t+t)/2 = t by ring] at hh

end Diagonal.Paths
