-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearPath
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! A dimension-free one-sided projection bound for the parameter selection.
We use a fixed numerical threshold and a deliberately slack constant. -/

def halfspace (u : V n) := {x | 1/2000 < dot u x}

lemma half_meas (u : V n) : MeasurableSet (halfspace u) :=
  measurableSet_lt measurable_const (dot_cont u).measurable

private lemma scalar_event (y : ℝ) :
    y^2 + 128*y ≤ 1/10 + (Real.exp (2*y) + Real.exp (-2*y))/512 +
      (if 1/2000 < y then 32768 else 0) := by
  have h : |y| / 2 ≤ Real.exp (|y|/2) := by linarith [Real.add_one_le_exp (|y|/2)]
  have he : y^4 ≤ 16 * (Real.exp (2*y) + Real.exp (-2*y)) := by
    have h4 := pow_le_pow_left₀ (by positivity) h 4
    rw [div_pow, ← Real.exp_natCast_mul, show (↑(4:ℕ) : ℝ) * (|y|/2) = 2*|y| by ring,
      show |y|^4 = y^4 by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, sq_abs, pow_mul]] at h4
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy] at h4
      linarith [Real.exp_pos (-2*y)]
    · rw [abs_of_nonpos hy, show 2 * -y = -2*y by ring] at h4
      linarith [Real.exp_pos (2*y)]
  by_cases hbig : 128^2 ≤ y^2
  · have h1 := mul_le_mul_of_nonneg_right hbig (sq_nonneg y)
    have h2 : y^2 + 128*y ≤ 2*y^2 := by nlinarith [sq_nonneg (y-128)]
    split <;> linarith
  · have hy : -128 < y := by nlinarith
    have hy' : y < 128 := by nlinarith
    have hp := add_pos (Real.exp_pos (2*y)) (Real.exp_pos (-2*y))
    split
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_right (show y ≤ 1/2000 by linarith)
        (by linarith : 0 ≤ y+128)]

private lemma exp_two_unit (u : V n) (hu : dot u u = 1)
    (a : ℝ) (ha : a^2 = 4) :
    (∫ x, Real.exp (a * dot u x) * cube n x) ≤ 9 := by
  have h (x : V n) : a * dot u x = dot (a • u) x := by
    rw [dot_comm (a • u), dot_smul, dot_comm]
  simp_rw [h]
  apply (mgf_bounds _).2.trans
  rw [dot_smul, dot_comm, dot_smul, hu, show a * (a * 1) / 2 = 1 + 1 by linarith, Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

lemma half_mass (u : V n) (hu : dot u u = 1) :
    1/1000000 ≤ mass ((halfspace u).indicator (cube n)) := by
  let p := cube n
  have hc := cube_isLaw n
  have ho := cube_off n
  let y := dot u
  let E (a : ℝ) := fun x => Real.exp (a * y x) * p x
  let A := (halfspace u).indicator p
  have hA : Integrable A := hc.integrable.indicator (half_meas u)
  have hi (a : ℝ) : Integrable (E a) := rel_int (F := fun x => Real.exp (a * dot u x))
    (by unfold dot; fun_prop)
  have h1 : Integrable (fun x => (1/10) * p x + (1/512) * (E 2 x + E (-2) x)) :=
    (hc.integrable.const_mul _).add (((hi 2).add (hi (-2))).const_mul _)
  have h2 : Integrable (fun x => (1/10) * p x + (1/512) * (E 2 x + E (-2) x) +
      32768 * A x) := h1.add (hA.const_mul _)
  have h3 : Integrable (fun x => y x * (y x * p x) + 128 * (y x * p x)) :=
    (dot_int' hc.integrable ho u u).add ((dot_int hc.integrable ho u).const_mul _)
  have h := integral_mono h3 h2 (by
    intro x
    have h' := mul_le_mul_of_nonneg_right (scalar_event (y x)) (hc.nonneg x)
    change y x * (y x * p x) + 128 * (y x * p x) ≤ (1/10) * p x +
      (1/512) * (E 2 x + E (-2) x) + 32768 * A x
    unfold E A halfspace p
    simp only [indicator, mem_ofPred_eq]
    unfold y at *
    split_ifs at * <;> linarith)
  have hE : Integrable (fun x => E 2 x + E (-2) x) := (hi 2).add (hi (-2))
  have hy : Integrable (fun x => y x * p x) := dot_int hc.integrable ho u
  have hyy : Integrable (fun x => y x * (y x * p x)) := dot_int' hc.integrable ho u u
  have hpi : Integrable p := hc.integrable
  rw [integral_add hyy (hy.const_mul _), integral_add h1 (hA.const_mul _),
    integral_add (hpi.const_mul _) (hE.const_mul _)] at h
  simp only [integral_const_mul, integral_add (hi 2) (hi (-2))] at h
  unfold E y p A at h
  rw [cube_prod hc, cube_dot hc, hc.mass, hu] at h
  unfold mass
  linarith [exp_two_unit u hu 2 (by norm_num), exp_two_unit u hu (-2) (by norm_num)]


lemma direction {v : V n} (hv : 0 < len v) :
    ∃ u : V n, dot u u = 1 ∧ ∀ x, dot v x = len v * dot u x := by
  refine ⟨(len v)⁻¹ • v, ?_, ?_⟩
  · rw [dot_smul, dot_comm, dot_smul, ← len_sq]; field_simp
  · intro x
    rw [dot_comm ((len v)⁻¹ • v), dot_smul, dot_comm]
    field_simp

lemma active_axis {f : Density n} {t δ : ℝ} {v : V n} (hf : IsLaw f)
    (ht : t ≤ 0) (hδ : δ ≤ 1/100000000) (ha : inactive f (tilt t v) ≤ δ) :
    |t| + len v ≤ 4000000000 * L1 (fun x => f x - cube n x) := by
  let p := tilt t v
  let A := {x | f x ≤ p x}
  let g := cube n
  let m := -t + len v / 2000
  have hm : 0 ≤ m := by unfold m; linarith [len_nonneg v]
  have hs : ∃ B : Set (V n), MeasurableSet B ∧ 1/1000000 ≤ mass (B.indicator g) ∧
      ∀ x ∈ B, m ≤ -t + dot v x := by
    rcases (len_nonneg v).eq_or_lt with h|h
    · have hv : v = 0 := by
        ext i
        have hi := Finset.single_le_sum (f := fun j => v j * v j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        change _ ≤ dot v v at hi
        rw [← len_sq, ← h] at hi
        change v i = 0
        nlinarith
      refine ⟨univ, MeasurableSet.univ, ?_, fun x _ => ?_⟩
      · simp [mass, g, (cube_isLaw n).mass]
        norm_num
      · unfold m
        rw [← h, hv]
        simp [dot]
    · obtain ⟨u, hu, hv⟩ := direction h
      refine ⟨halfspace u, half_meas _, half_mass _ hu, fun x hx => ?_⟩
      rw [hv]
      change 1/2000 < dot u x at hx
      unfold m
      linarith [mul_le_mul_of_nonneg_left hx.le h.le]
  obtain ⟨B,hB,hb,hv⟩ := hs
  have hc := cube_isLaw n
  have hA : MeasurableSet A := measurableSet_le hf.upper.measurable (tilt_meas t v)
  have hI : Integrable (B.indicator g) := hc.integrable.indicator hB
  have hJ : Integrable (A.indicator g) := hc.integrable.indicator hA
  have h : m * (mass (B.indicator g) - mass (A.indicator g)) ≤
      L1 (fun x => f x - cube n x) := by
    unfold mass L1
    rw [← integral_sub hI hJ, ← integral_const_mul]
    apply integral_mono ((hI.sub' hJ).const_mul _) (hf.integrable.sub' hc.integrable).abs
    intro x
    change m * (B.indicator g x - A.indicator g x) ≤ |f x - cube n x|
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      by_cases hy : x ∈ A
      · rw [indicator_of_mem hy, sub_self, mul_zero]
        exact abs_nonneg _
      rw [indicator_of_notMem hy, sub_zero]
      have hp : p x < f x := lt_of_not_ge hy
      have h1 : m + 1 ≤ Real.exp (-t + dot v x) := by
        linarith [hv x hx, Real.add_one_le_exp (-t + dot v x)]
      apply le_trans _ (le_abs_self _)
      unfold p tilt relative factor at hp
      unfold g
      linarith [mul_le_mul_of_nonneg_right h1 (hc.nonneg x)]
    · rw [indicator_of_notMem hx]
      exact (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr
        (indicator_nonneg (fun y _ => hc.nonneg y) x))).trans (abs_nonneg _)
  have h' : mass (A.indicator g) ≤ 1/100000000 := ha.trans hδ
  have hl : 1/2000000 ≤ mass (B.indicator g) - mass (A.indicator g) := by linarith
  have hh := (mul_le_mul_of_nonneg_left hl hm).trans h
  rw [abs_of_nonpos ht]
  unfold m at hh
  linarith


end Linear
end Diagonal
