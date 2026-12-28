-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftGeometry
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}
open OneDim.Projection

variable (P : Potential f) (i : Fin (n+1))

theorem rad_positive {t : ℝ} {x : V n} (h : 0 < rad P i k t x) :
    0 < f (i.insertNth t x) ∧
    rad P i k t x = 1-P.W (i.insertNth t x)/k := by
  unfold rad Match.Potential.height at *
  split at h
  next hx =>
    have h' : 0 < 1-P.W (i.insertNth t x)/k := by simpa [lt_max_iff] using h
    rw [ite_eq_left hx,max_eq_right h'.le]
    exact ⟨hx,rfl⟩
  exact (lt_irrefl _ h).elim

theorem rad_combo {s t : ℝ} {x y : V n} {a b : ℝ}
    (hx : 0 < rad P i k s x) (hy : 0 < rad P i k t y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*rad P i k s x + b*rad P i k t y ≤
      rad P i k (a*s+b*t) (a • x + b • y) := by
  obtain ⟨hp,h1⟩ := rad_positive P i hx
  obtain ⟨hq,h2⟩ := rad_positive P i hy
  obtain ⟨hr,h3⟩ := W_combo P hp hq ha hb hab
  rw [h1,h2,rad,Match.Potential.height,combo,ite_eq_left hr]
  refine le_trans ?_ (le_max_right _ _)
  have h4 := div_le_div_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) k)
  simp only [add_div,mul_div_assoc] at h4
  linarith only [hab,h4]

theorem density_chord (hk : 0 < k) (s t : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Chord (density P i k s) (density P i k t) (density P i k (a*s+b*t)) a b := by
  intro x y hx hy
  have hpos (u : ℝ) (z : V n) (hh : 0 < density P i k u z) : 0 < rad P i k u z := by
    refine (rad_nn P i k _ _).lt_of_ne ?_
    intro he
    simp [density,← he,hk.ne'] at hh
  have hx' := hpos _ _ hx
  have hy' := hpos _ _ hy
  have hmid : 0 < a*rad P i k s x + b*rad P i k t y := by
    rcases ha.eq_or_lt with he|he
    · rw [← he,zero_mul,zero_add]
      exact mul_pos (by linarith) hy'
    exact add_pos_of_pos_of_nonneg (mul_pos he hx') (mul_nonneg hb hy'.le)
  have h1 := rad_combo P i hx' hy' ha hb hab
  refine ⟨pow_pos (hmid.trans_le h1) _,?_⟩
  have hh := convexOn_exp.2 (mem_univ (Real.log (rad P i k s x)))
    (mem_univ (Real.log (rad P i k t y))) ha hb hab
  simp only [smul_eq_mul, Real.exp_log hx',Real.exp_log hy'] at hh
  have h2 := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at h2
  simp only [density,Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left (h2.trans (Real.log_le_log hmid h1))
    (Nat.cast_nonneg (α := ℝ) k)]

theorem box_density (ho : OnCube f) (hk : 0 < k) (t : ℝ) :
    BoxFunction (density P i k t) := by
  have h1 : Continuous (fun y : V n => (i.insertNth t y : V (n+1))) := by
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨continuous_const,fun j => continuous_apply _⟩
  have h2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Chord (density P i k t) (density P i k t) (density P i k t) a b := by
    simpa only [← add_mul,hab,one_mul] using density_chord P i hk t t ha hb hab
  refine ⟨density_nn _ _ _ _,density_off P i ho hk _,
    ((P.height_meas k).comp h1.measurable).pow_const _,
    ⟨1,fun x => pow_le_one₀ (rad_nn _ _ _ _ _) (rad_le _ _ _ _ _)⟩,?_,?_⟩
  · exact fun _ hx _ hy _ _ ha hb hab => (h2 ha hb hab _ _ hx hy).1
  exact fun _ hx _ hy _ _ ha hb hab => (h2 ha hb hab _ _ hx hy).2

theorem mass_log (ho : OnCube f) (hk : 0 < k) :
    ConcaveOn ℝ {t | 0 < mass P i k t} (fun t => Real.log (mass P i k t)) := by
  have h (s t a b : ℝ) (hs : 0 < mass P i k s) (ht : 0 < mass P i k t)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Real.exp (a*Real.log (mass P i k s)+b*Real.log (mass P i k t)) ≤
        mass P i k (a*s+b*t) :=
    pl_box n (box_density P i ho hk _) (box_density P i ho hk _) (box_density P i ho hk _)
      hs ht ha hb hab (density_chord P i hk _ _ ha hb hab)
  refine ⟨fun s hs t ht a b ha hb hab => (Real.exp_pos _).trans_le (h s t a b hs ht ha hb hab),?_⟩
  intro s hs t ht a b ha hb hab
  have he := Real.log_le_log (Real.exp_pos _) (h s t a b hs ht ha hb hab)
  rw [Real.log_exp] at he
  exact he

end Diagonal.Paths.Lifting
