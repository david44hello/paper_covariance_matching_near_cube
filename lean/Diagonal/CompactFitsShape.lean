-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsBackground
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

abbrev unit := Ioo (-1:ℝ) 1
abbrev half := Icc (-(1/2):ℝ) (1/2)

theorem inside {t : ℝ} (ht : t ∈ half) : t ∈ unit := ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem half_arg {t : ℝ} (ht : t ∈ unit) : t/2 ∈ half :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- Uniform and integrated bounds for a nonnegative upper envelope of
the potential above one affine minorant. -/
structure Shape (V : ℝ → ℝ) (d δ : ℝ) where
  a : ℝ
  c : ℝ
  U : ℝ → ℝ
  d0 : 0 ≤ d
  small : d ≤ δ^2/8
  pos : 0 < δ
  one : δ ≤ 1
  nn : ∀ x, 0 ≤ U x
  inner : ∀ x ∈ half, U x ≤ d
  wide : ∀ x ∈ Icc (-(3/4):ℝ) (3/4), U x ≤ 2*d
  sup : ∀ x ∈ unit, U x ≤ δ^2/8
  int : Integrable U
  bound : (∫ t, U t) ≤ d
  sides : ∀ t ∈ unit, 0 ≤ V t+a+c*t ∧ V t+a+c*t ≤ U t

theorem Shape.excess {V : ℝ → ℝ} (p : Shape V d δ) {x y : ℝ}
    (hx : x ∈ unit) (hy : y ∈ unit) :
    Real.exp (gap V x y) - 1 ≤ p.U x + p.U y ∧ p.U x + p.U y ≤ δ^2 := by
  have ho : (x+y)/2 ∈ unit :=
    ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  have h1 : 2*gap V x y ≤ p.U x + p.U y := by
    unfold gap
    linarith only [(p.sides _ hx).2,(p.sides _ hy).2,(p.sides _ ho).1]
  have h2 : p.U x + p.U y ≤ δ^2 := by linarith [p.sup _ hx,p.sup _ hy,sq_nonneg δ]
  refine ⟨?_,h2⟩
  rcases le_total (gap V x y) 0 with h|h
  · linarith [Real.exp_le_one_iff.mpr h,p.nn x,p.nn y]
  have hg : |gap V x y| ≤ 1 := by rw [abs_of_nonneg h]; nlinarith [p.pos,p.one]
  have he := (abs_le.mp (Real.abs_exp_sub_one_le hg)).2
  rw [abs_of_nonneg h] at he
  linarith

/-- A convex superlevel set containing almost every point of the
interval contains the entire open interval. -/
theorem lower_everywhere {s : ℝ} (h : Flat f s) (hs : 0 < s) (h1 : s < 1)
    (E : Expansion (marginal f i) A d) (x : ℝ) (hx : x ∈ unit) :
    1-s ≤ 2*marginal f i x := by
  have aux (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      ∃ y ∈ Ioo a b, |y| < 1 ∧ 1-s ≤ 2*marginal f i y := by
    have hm : volume (Ioo a b) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have : NeZero (volume.restrict (Ioo a b) : Measure ℝ) :=
      ⟨fun hz => hm (Measure.restrict_eq_zero.mp hz)⟩
    obtain ⟨y,hy,ht⟩ := ((ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo).and
      (ae_restrict_of_ae (h i))).exists
    have hy' : |y| < 1 := abs_lt.mpr ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩
    have hh := (abs_le.mp (ht hy'.le)).1
    unfold shift at hh
    exact ⟨y,hy,hy',by linarith⟩
  obtain ⟨y,hy,hy'⟩ := aux (-1) x le_rfl hx.2.le hx.1
  obtain ⟨z,hz,hz'⟩ := aux x 1 hx.1.le le_rfl hx.2
  exact ((E.levels s hs h1).ordConnected.out hy' hz' ⟨hy.2.le,hz.1.le⟩).2

/-- Uniform flatness makes the residual in Lemma 2.1 uniformly small
even arbitrarily close to the two ends. -/
theorem shape (E : Expansion (marginal f i) A d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ δ^2/256) (hf : Flat f s)
    (hd : A*d ≤ (δ^2/256)^2) :
    Nonempty (Shape (potential f i) (8*A*d) δ) := by
  let w := fun x => 4 * (line x * E.u x)
  let U := unit.indicator w
  have h0 := (abs_nonneg _).trans E.height
  have hw (x) (hx : x ∈ unit) : U x = 2*E.u x := by
    rw [show U x = w x from indicator_of_mem hx _]
    simp only [w,line,ite_eq_left (abs_lt.mpr hx).le]
    ring
  have hq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hq' : (δ^2/256)^2 ≤ δ^2/256 := by nlinarith [sq_nonneg δ]
  have hu (t) (ht : t ∈ unit) : E.u t ≤ δ^2/16 := by
    have ht' : |t| < 1 := abs_lt.mpr ht
    have h1 := E.formula t ht'
    have h2 := lower_everywhere hf hs (by linarith) E t ht
    have h3 : |E.slope| ≤ δ^2/256 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      exact E.tilt.trans hd
    have h4 : |E.h+E.slope*t| ≤ 2*(δ^2/256) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [E.height,mul_le_of_le_one_right (abs_nonneg E.slope) ht'.le]
    have h5 := (abs_le.mp (Real.abs_exp_sub_one_le (show |E.h+E.slope*t| ≤ 1 by linarith))).2
    have ha := (E.bounds t ht').2.1
    have hb := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr ha)
    linarith only [h1,h2,hb,h4,hs',mul_nonneg (abs_nonneg (E.h+E.slope*t)) (E.bounds t ht').1,
      sq_nonneg δ]
  have hi : Integrable w := E.integrable.const_mul _
  have hi' : Integrable U := hi.indicator measurableSet_Ioo
  refine ⟨⟨E.h,E.slope,U,by linarith,by linarith,hδ,hδ1,?_,?_,?_,?_,hi',?_,?_⟩⟩
  · intro t
    by_cases ht : t ∈ unit
    · rw [hw t ht]
      exact mul_nonneg (by norm_num) (E.bounds _ (abs_lt.mpr ht)).1
    exact (indicator_of_notMem ht w).ge
  · intro t ht
    rw [hw t (inside ht)]
    have hx := E.bounds _ (abs_lt.mpr (inside ht))
    nlinarith [hx.1,hx.2.2,show |t| ≤ 1/2 from abs_le.mpr ht]
  · intro t ht
    have ht' : t ∈ unit := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [hw t ht']
    have hx := E.bounds _ (abs_lt.mpr ht')
    nlinarith [hx.1,hx.2.2,show |t| ≤ 3/4 from abs_le.mpr ht]
  · intro t ht
    rw [hw _ ht]
    linarith [hu t ht]
  · have hh : U =ᵐ[volume] w := by
      filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with x hx hx'
      by_cases h : x ∈ unit
      · exact indicator_of_mem h _
      have hx0 : ¬ |x| ≤ 1 := by
        rw [abs_le]
        exact fun ha => h ⟨lt_of_le_of_ne ha.1 hx'.symm,lt_of_le_of_ne ha.2 hx⟩
      rw [show U x = 0 from indicator_of_notMem h w]
      simp [w,line,hx0]
    rw [integral_congr_ae hh]
    unfold w
    rw [integral_const_mul]
    linarith [E.residual]
  intro t ht
  have hl := log_loss (E.bounds t (abs_lt.mpr ht)).1 (by linarith [hu t ht])
  rw [hw t ht,potential,E.formula t (abs_lt.mpr ht),
    Real.log_mul (Real.exp_pos _).ne' (by linarith [hu t ht]),Real.log_exp]
  constructor <;> linarith [hl.1,hl.2]

end Diagonal.CompactFits

