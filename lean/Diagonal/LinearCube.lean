-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearCore
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Cube moments needed to expand the tilt and integrate linear forms. -/

def box (y : ℝ) := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)/2) y

lemma box_prod (x : V n) : ∏ i, box (x i) = cube n x := by
  have hQ : Q n = univ.pi fun _ => Icc (-1 : ℝ) 1 := by
    ext y
    simp only [Q, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_const, abs_le, mem_Icc]
  have hV : volume.real (Q n) = (2 : ℝ)^n := by
    rw [hQ, Measure.real, volume_pi, Measure.pi_pi]
    norm_num [Real.volume_Icc, ENNReal.toReal_pow]
  by_cases hx : x ∈ Q n
  · have h (i : Fin n) : box (x i) = 1/2 :=
      indicator_of_mem (show x i ∈ Icc (-1 : ℝ) 1 from abs_le.mp (hx i)) _
    simp [h, cube, uniform, hx, hV, one_div]
  · rw [cube_off n x hx]
    change ¬ ∀ i, |x i| ≤ 1 at hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (show box (x i) = 0 by simp [box, ← abs_le, hi, Set.indicator, mem_Icc])

lemma box_mul (φ : ℝ → ℝ) :
    (∫ y, φ y * box y) = (∫ y in (-1 : ℝ)..1, φ y) * (1/2 : ℝ) := by
  have he : (fun y => φ y * box y) = (Icc (-1 : ℝ) 1).indicator (fun y => φ y * (1/2)) := by
    funext y
    simp [box, Set.indicator, mul_ite]
  rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_mul_const]

lemma box_one : (∫ y, (1:ℝ) * box y) = 1 := by
  rw [box_mul (fun _ => 1)]
  norm_num

lemma box_id : (∫ y, y * box y) = 0 := by
  rw [box_mul (fun y => y), integral_id]
  norm_num

lemma box_sq : (∫ y, (y * y) * box y) = 1/3 := by
  simp_rw [← sq]
  rw [box_mul (fun y => y^2), integral_pow]
  norm_num

lemma box_eq (φ : Fin n → ℝ → ℝ) :
    (∫ x : V n, (∏ i, φ i (x i)) * cube n x) = ∏ i, ∫ y, φ i y * box y := by
  simp_rw [← box_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i y => φ i y * box y)

lemma cube_first (i : Fin n) : mean (cube n) i = 0 := by
  have h := box_eq (fun j y => if j = i then y else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h.trans (Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [↓reduceIte]; exact box_id))

lemma cube_second (i j : Fin n) :
    (∫ x : V n, (x i * x j) * cube n x) = if i = j then 1/3 else 0 := by
  have h := box_eq (fun k y => (if k = i then y else 1) * (if k = j then y else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    rw [Finset.prod_eq_single i]
    · simpa using box_sq
    · intro k _ hk
      simpa [hk] using box_one
    · simp
  · rw [ite_eq_right hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij] using box_id)


lemma cube_dot (hc : IsLaw (cube n)) (v : V n) :
    (∫ x, dot v x * cube n x) = 0 := by
  rw [← proj_eq hc.integrable (cube_off n)]
  simp [proj, dot, cube_first]

lemma cube_prod (hc : IsLaw (cube n)) (u v : V n) :
    (∫ x, dot u x * (dot v x * cube n x)) = dot u v / 3 := by
  have hi := dot_int hc.integrable (cube_off n) v
  have ho : OnCube (fun x => dot v x * cube n x) := by
    intro x hx
    simp [cube_off n x hx]
  rw [← proj_eq hi ho]
  have hm (i : Fin n) : mean (fun x => dot v x * cube n x) i = v i / 3 := by
    have he (x : V n) : x i * (dot v x * cube n x) = dot v x * (x i * cube n x) := by ring
    simp only [mean, he]
    rw [← proj_eq (coord_int hc.integrable (cube_off n) i) (by
      intro x hx; simp [cube_off n x hx])]
    simp only [proj, dot, mean, ← mul_assoc, cube_second]
    simp [mul_ite, div_eq_mul_inv]
  unfold proj
  rw [show mean (fun x => dot v x * cube n x) = (fun i => v i / 3) by ext i; exact hm i]
  simp only [dot, ← mul_div_assoc, Finset.sum_div]

lemma cube_abs (hc : IsLaw (cube n)) (v : V n) :
    (∫ x, |dot v x * cube n x|) ≤ len v := by
  rcases (len_nonneg v).eq_or_lt with hz | hv
  · have h : v = 0 := by
      ext i
      have hi := Finset.single_le_sum (f := fun j => v j * v j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change _ ≤ dot v v at hi
      rw [← len_sq, ← hz] at hi
      change v i = 0
      nlinarith
    subst v
    simp [dot, len]
  have hi : Integrable (fun x => dot v x * (dot v x * cube n x) + len v ^ 2 * cube n x) :=
    (dot_int' hc.integrable (cube_off n) v v).add (hc.integrable.const_mul (len v ^ 2))
  have h := integral_mono (((dot_int hc.integrable (cube_off n) v).abs).const_mul (2 * len v))
    hi
    (by
      intro x
      change 2 * len v * |dot v x * cube n x| ≤
        dot v x * (dot v x * cube n x) + len v ^ 2 * cube n x
      rw [abs_mul, abs_of_nonneg (hc.nonneg x)]
      have h' := mul_nonneg (sq_nonneg (|dot v x| - len v)) (hc.nonneg x)
      rw [sub_sq, sq_abs] at h'
      linarith)
  rw [integral_const_mul, integral_add (dot_int' hc.integrable (cube_off n) v v)
    (hc.integrable.const_mul _), integral_const_mul, cube_prod hc, hc.mass, ← len_sq] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * len v by positivity)
  nlinarith


end Linear
end Diagonal
