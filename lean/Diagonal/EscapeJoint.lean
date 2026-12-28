-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeMajor
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Two-coordinate tail domination. The input is a bounded midpoint
log-concave joint density and its marginalization formulas. -/

variable {g h : ℝ → ℝ} {p q B : ℝ} {r : ℝ → ℝ → ℝ}

def rowConst (B : ℝ) := 8 * Real.sqrt B * (height B * Real.exp 1)
def jointConst (B : ℝ) := (rowConst B * (4 * width B)) ^ 2

theorem mid_integral {u : ℝ → ℝ} (hu : Integrable u) (y : ℝ) :
    Integrable (fun v => u ((y + v) / 2)) ∧
    (∫ v, u ((y + v) / 2)) = 2 * ∫ z, u z := by
  refine ⟨(hu.comp_div (by norm_num : (2:ℝ) ≠ 0)).comp_add_left y, ?_⟩
  rw [integral_add_left_eq_self (fun t => u (t / 2)) y, Measure.integral_comp_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), smul_eq_mul]

theorem upper_mid (h : One g p B) (hp : 0 < p) (hB : 1 ≤ B) (x : ℝ) :
    ∃ s : ℝ, 1/4 ≤ g s ∧
      g ((x+s)/2) ≤ height B * Real.exp 1 * kernel (2*(width B*p)) x := by
  let s := if 0 ≤ x then 1-B*p else -(1-B*p)
  refine ⟨s, ?_, (h.tail_bound hp hB _).trans ?_⟩
  · unfold s
    split
    · exact h.right hp
    · exact h.left hp
  have h1 : |x| + 1 - B*p ≤ 2 * |(x+s)/2| := by
    unfold s
    split
    · rename_i hx
      rw [abs_of_nonneg hx]
      linarith only [le_abs_self ((x+(1-B*p))/2)]
    rename_i hx
    rw [abs_of_neg (lt_of_not_ge hx)]
    linarith only [neg_le_abs ((x+ -(1-B*p))/2)]
  have h2 : excess x ≤ 2 * excess ((x+s)/2) + 2 * (width B*p) := by
    have hw := mul_le_mul_of_nonneg_right (show B ≤ 2 * width B by unfold width; linarith) hp.le
    unfold excess
    refine max_le ?_ ?_
    · linarith only [hw, h1, le_max_left (|(x+s)/2| - 1) (0:ℝ)]
    · have ha : 0 < width B * p := mul_pos (width_pos hB) hp
      positivity
  rw [mul_assoc (height B), kernel, kernel, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (height_pos hB).le
  have ha : 0 < width B * p := mul_pos (width_pos hB) hp
  have hw := width_pos hB
  field_simp
  linarith only [h2]

theorem row_bound (hg : One g p B) (hp : 0 < p) (hB : 1 ≤ B)
    (hn : ∀ x y, 0 ≤ r x y) (hb : ∀ x y, r x y ≤ B)
    (hm : ∀ x y s v, r x y * r s v ≤ r ((x+s)/2) ((y+v)/2) ^ 2)
    (hi : ∀ x, Integrable (r x) ∧ (∫ y, r x y) = g x)
    (x y : ℝ) :
    Real.sqrt (r x y) ≤ rowConst B * kernel (2*(width B*p)) x := by
  obtain ⟨s, hs, hx⟩ := upper_mid hg hp hB x
  obtain ⟨hint, hval⟩ := mid_integral (hi ((x+s)/2)).1 y
  have hb0 : 0 ≤ B := by linarith
  have ht := integral_mono ((hi s).1.const_mul (Real.sqrt (r x y)))
    (hint.const_mul (Real.sqrt B)) (by
      intro v
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hn _ _))
      rw [mul_pow, mul_pow, Real.sq_sqrt (hn _ _), Real.sq_sqrt hb0]
      have h1 := mul_le_mul_of_nonneg_left (hm x y s v) (hn s v)
      have h2 := mul_le_mul_of_nonneg_right (hb s v) (sq_nonneg (r ((x+s)/2) ((y+v)/2)))
      linarith only [h1, h2])
  rw [integral_const_mul, integral_const_mul, (hi s).2, hval, (hi _).2] at ht
  unfold rowConst
  linarith only [ht, mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (r x y)),
    mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg B)]

structure Two (f : Density n) (i j : Fin n) (g h : ℝ → ℝ) (B : ℝ)
    (r : ℝ → ℝ → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ r x y
  bounded : ∀ x y, r x y ≤ B
  mid : ∀ x y s v, r x y * r s v ≤ r ((x+s)/2) ((y+v)/2) ^ 2
  row : ∀ x, Integrable (r x) ∧ (∫ y, r x y) = g x
  col : ∀ y, Integrable (fun x => r x y) ∧ (∫ x, r x y) = h y
  rectangles : ∀ a b : Set ℝ, MeasurableSet a → MeasurableSet b →
    (∫ x in {x | x i ∈ a} ∩ {x | x j ∈ b}, f x) = ∫ t in a, ∫ u in b, r t u

theorem joint_bound {i j : Fin n} (hf : IsLaw f)
    (hB : 1 ≤ B) (hg : One g (coordEscape f i) B) (hh : One h (coordEscape f j) B)
    (hr : Two f i j g h B r) :
    (∫ x in tail i ∩ tail j, f x) ≤ jointConst B * coordEscape f i * coordEscape f j := by
  rcases (coord_nn hf i).eq_or_lt with hz | hp
  · have ht := setIntegral_mono_set hf.integrable.integrableOn (Eventually.of_forall hf.nonneg)
      (Eventually.of_forall (show tail i ∩ tail j ⊆ tail i from inter_subset_left))
    change _ ≤ coordEscape f i at ht
    simpa [← hz] using ht
  rcases (coord_nn hf j).eq_or_lt with hz | hq
  · have ht := setIntegral_mono_set hf.integrable.integrableOn (Eventually.of_forall hf.nonneg)
      (Eventually.of_forall (show tail i ∩ tail j ⊆ tail j from inter_subset_right))
    change _ ≤ coordEscape f j at ht
    simpa [← hz] using ht
  have hw := width_pos hB
  let a := 2 * (width B * coordEscape f i)
  let b := 2 * (width B * coordEscape f j)
  let C := rowConst B
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hpt (x y : ℝ) : r x y ≤ (C * kernel a x * C) * kernel b y := by
    have h1 := row_bound hg hp hB hr.nn hr.bounded hr.mid hr.row x y
    have h2 := row_bound (r := fun y x => r x y) hh hq hB (fun y x => hr.nn x y)
      (fun y x => hr.bounded x y) (fun y x v s => hr.mid x y s v) hr.col y x
    rw [← Real.sq_sqrt (hr.nn x y), pow_two, mul_assoc (C * kernel a x)]
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h1)
  have he (x : ℝ) : (∫ y in outer, r x y) ≤ (2*b*C^2) * kernel a x := by
    have hle := integral_mono_of_nonneg
      (show 0 ≤ᵐ[volume.restrict outer] r x from Eventually.of_forall (hr.nn x))
      ((kernel_int_outer hb).const_mul (C * kernel a x * C))
      (Eventually.of_forall (hpt x))
    rw [integral_const_mul, kernel_mass_outer hb] at hle
    exact hle.trans_eq (by ring)
  have hle := integral_mono_of_nonneg
    (show 0 ≤ᵐ[volume.restrict outer] fun x => ∫ y in outer, r x y from
      Eventually.of_forall fun x => integral_nonneg (hr.nn x))
    ((kernel_int_outer ha).const_mul (2*b*C^2)) (Eventually.of_forall he)
  rw [integral_const_mul, kernel_mass_outer ha] at hle
  exact (hr.rectangles outer outer measurable_outer measurable_outer).le.trans
    (hle.trans_eq (by unfold a b C jointConst; ring))

end Escape
end Diagonal
