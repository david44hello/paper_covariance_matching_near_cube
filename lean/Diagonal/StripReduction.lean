-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripCore
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

/-- Only the separated, uncentered conclusion of Theorem 1.2. -/
def StripPeakBranch (p₀ c C : ℝ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {f : Density n} {p : ℝ},
  IsLaw f → OnCube f → 0 < p → p ≤ p₀ → Peak f p →
  C * Real.sqrt p ≤ tv f (cube n) →
  modelZ p + c * p * (deltaDist f p)^2 ≤ Z f

namespace StripProof
variable {n : ℕ} {p : ℝ} {K : Set (V n)}

theorem uniform_cube (hK : Body K) (hsub : K ⊆ Q n)
    (hp : 0 < p) (hp' : p < 1) (hv : volume.real K = p * 2 ^ n) :
    OnCube (uniform K) ∧ Peak (uniform K) p ∧ tv (uniform K) (cube n) = 1 - p := by
  have hc : ∀ x, 0 ≤ cube n x := by
    intro x
    unfold cube uniform
    apply Set.indicator_nonneg
    intros
    positivity
  have hi : ∀ x ∈ K, p * uniform K x = cube n x := by
    intro x hx
    rw [uniform, indicator_of_mem hx, cube, uniform, indicator_of_mem (hsub hx), hv, box_volume]
    field_simp
  have ho : ∀ x, x ∉ K → uniform K x = 0 := fun x hx => indicator_of_notMem hx _
  refine ⟨fun x hx => ho x (mt (@hsub x) hx), Eventually.of_forall ?_, ?_⟩
  · intro x
    rw [le_div_iff₀ hp, mul_comm]
    by_cases hx : x ∈ K
    · exact (hi x hx).le
    · rw [ho x hx, mul_zero]
      exact hc x
  have hu := uniform_int hK
  have hq : Integrable (cube n) :=
    (integrable_indicator_iff (box_compact n).measurableSet).mpr
      (integrableOn_const (box_compact n).measure_lt_top.ne)
  have hqm : (∫ x, cube n x) = 1 := by
    rw [cube, uniform, integral_indicator_const _ (box_compact n).measurableSet,
      smul_eq_mul, box_volume, mul_inv_cancel₀ (by positivity)]
  have he : ∀ x, |uniform K x - cube n x| =
      uniform K x + cube n x - 2 * p * uniform K x := by
    intro x
    by_cases hx : x ∈ K
    · have hu' : 0 ≤ uniform K x := by
        rw [uniform, indicator_of_mem hx]
        positivity
      rw [← hi x hx, abs_of_nonneg (by nlinarith)]
      ring
    · rw [ho x hx, zero_sub, abs_neg, abs_of_nonneg (hc x)]
      ring
  simp_rw [tv, he]
  have ht : Integrable (fun x => uniform K x + cube n x) := hu.add hq
  rw [integral_sub ht (hu.const_mul (2 * p)), integral_add hu hq,
    integral_const_mul, uniform_mass hK, hqm]
  ring

/-- The constants in the threshold depend only on those of the peak branch. -/
def cutoff (p₀ C : ℝ) := min p₀ (min (1/2) (1 / (4 * C ^ 2)))

theorem small {p₀ c C : ℝ} (hC : 0 < C) (hc : 0 < c)
    (peak : StripPeakBranch p₀ c C) (hn : 2 ≤ n)
    (hK : Body K) (hLaw : IsLaw (uniform K)) (hsub : K ⊆ Q n)
    (hp : 0 < p) (hp' : p ≤ cutoff p₀ C) (hv : volume.real K = p * 2 ^ n) :
    4 * radius p ^ 2 * (1 - radius p)^2 + c * p^2 * deltaDist (uniform K) p ^ 2 ≤
      p * Z (uniform K) ∧
    (Z (uniform K) = modelZ p → IsStrip K p) := by
  obtain ⟨hp₀,hp2,hpC⟩ : p ≤ p₀ ∧ p ≤ 1/2 ∧ p ≤ 1 / (4 * C ^ 2) := by
    simpa only [cutoff, le_min_iff] using hp'
  have hp1 : p < 1 := by linarith
  obtain ⟨hon,hpk,htv⟩ := uniform_cube hK hsub hp hp1 hv
  have hdist : C * Real.sqrt p ≤ tv (uniform K) (cube n) := by
    rw [htv]
    have hsq : (C * Real.sqrt p)^2 ≤ (1/2 : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]
      linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 4 * C ^ 2)).mp hpC]
    nlinarith
  have h := peak hn hLaw hon hp hp₀ hpk hdist
  constructor
  · calc
      _ = p * (modelZ p + c * p * deltaDist (uniform K) p ^ 2) := by
        unfold modelZ
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le
  · intro he
    apply isStrip_of_zero hn hp hp1 hK
    by_contra hd
    have pos : 0 < c * p * deltaDist (uniform K) p ^ 2 :=
      mul_pos (mul_pos hc hp) (sq_pos_of_ne_zero hd)
    linarith

end StripProof
end Diagonal
