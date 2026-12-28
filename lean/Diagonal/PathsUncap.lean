-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsTail
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

theorem cap_limit (x : ℝ) : Tendsto (fun p => cap p x) atTop (𝓝 (Real.exp x)) := by
  have h1 : Tendsto (fun p : ℝ => Real.exp x / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (tendsto_const_nhds (x := Real.exp x)).div (h1.const_add 1)
    (show (1:ℝ) + 0 ≠ 0 by norm_num)
  simp only [add_zero,div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  simp only [Pi.div_apply]
  unfold cap
  field_simp

theorem geometric_bound {a b : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, b k = a (k+1) - a k)
    (hzero : ∀ k, b k = 0 → b (k+1) = 0)
    (hm : ∀ k, b k * b (k+2) ≤ b (k+1)^2)
    (h : 2*b 1 ≤ b 0) (k : ℕ) :
    a (k+1) ≤ a 1 + 2*b 1 := by
  have hr (j : ℕ) : 2*b (j+1) ≤ b j := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rcases (hb j).eq_or_lt with hz | hp
      · rw [hzero _ (hzero _ hz.symm),hzero _ hz.symm]
        norm_num
      apply le_of_mul_le_mul_left _ hp
      linarith only [hm j,mul_le_mul_of_nonneg_right ih (hb (j+1))]
  have hs : a (k+1) + 2*b (k+1) ≤ a 1 + 2*b 1 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith only [ih,hr (k+1),hstep (k+1)]
  linarith [hb (k+1)]

variable {f : Density (n+1)} {i : Fin (n+1)} {t : ℝ}

theorem uncap (hP : Prekopa) (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1))
    (t : ℝ) (v : V n) {q p : ℝ} (hq : 1 < q) (hp : 0 < p)
    (h : 2 * profile f i v (inc q (q*p)) t ≤ profile f i v (inc q p) t) :
    profile f i v Real.exp t ≤ profile f i v (cap (q*p)) t +
      2 * profile f i v (inc q (q*p)) t := by
  have hq0 : 0 < q := by linarith
  let u (k : ℕ) := q^k * p
  let a (k : ℕ) := profile f i v (cap (u k)) t
  let b (k : ℕ) := profile f i v (inc q (u k)) t
  have hu (k) : 0 < u k := by unfold u; positivity
  have hu' (k) : u (k+1) = q*u k := by unfold u; rw [pow_succ']; ring
  have hb (k) : 0 ≤ b k :=
    integral_nonneg fun y => mul_nonneg (inc_nn hq.le (hu _) _) (hf.nonneg _)
  have hstep (k) : b k = a (k+1) - a k := by
    unfold b a
    rw [hu',profile_sub hf ho i t v hq.le (hu _)]
  have hz (k) (hk : b k = 0) : b (k+1) = 0 := by
    have hc := inc_cont hq.le (hu k)
    have hi := section_int hf ho i t (W := fun y => inc q (u k) (L v y)) (by unfold L; fun_prop)
    have he := (integral_eq_zero_iff_of_nonneg
      (fun y => mul_nonneg (inc_nn hq.le (hu k) _) (show 0 ≤ sectionAt f i t y from hf.nonneg _))
      hi).mp hk
    apply integral_eq_zero_of_ae
    filter_upwards [he] with y hy
    have hpos : 0 < inc q (u k) (L v y) := by
      rw [inc_eq hq.le (hu _)]
      have := sub_pos.mpr hq
      have := hu k
      positivity
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hy).resolve_left hpos.ne')
  have hm (k) : b k * b (k+2) ≤ b (k+1)^2 := by
    unfold b
    rw [hu' (k+1),hu' k]
    exact gap_mid hP hf ho i t v hq.le (hu k)
  have hinit : 2*b 1 ≤ b 0 := by simpa [b,u] using h
  have hlim : Tendsto (fun k => u (k+1)) atTop atTop := by
    exact ((tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_add_atTop_nat 1)).atTop_mul_const hp
  have hl : Tendsto (fun k => a (k+1)) atTop (𝓝 (profile f i v Real.exp t)) := by
    have hg := section_int hf ho i t (W := fun y => Real.exp (L v y)) (by unfold L; fun_prop)
    refine tendsto_integral_of_dominated_convergence
      (fun y => Real.exp (L v y) * sectionAt f i t y) ?_ hg ?_ ?_
    · intro k
      have hc := (cap_test (hu (k+1))).1
      exact (section_int hf ho i t (W := fun y => cap (u (k+1)) (L v y))
        (by unfold L; fun_prop)).aestronglyMeasurable
    · intro k
      filter_upwards with y
      have ht' : 0 ≤ sectionAt f i t y := hf.nonneg _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cap_bound (hu _) _).1 ht')]
      exact mul_le_mul_of_nonneg_right (cap_bound (hu _) _).2.2 ht'
    · filter_upwards with y
      exact ((cap_limit _).comp hlim).mul_const _
  have hle := le_of_tendsto hl (Eventually.of_forall (geometric_bound hb hstep hz hm hinit))
  simpa [a,b,u] using hle

end Diagonal.Paths
