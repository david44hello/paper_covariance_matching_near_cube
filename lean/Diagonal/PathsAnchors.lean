-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsUncap
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

/-! Algebraic bounds on a pair of opposite scalar tests, followed by
the untruncation and midpoint argument. -/

theorem cap_floor {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hr' : r ≤ K) (h : 1 ≤ r*K)
    (x : ℝ) : r/2 ≤ cap K x + r^2 * cap K (-x) := by
  rcases le_total r (Real.exp x) with hx | hx
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (cap_bound hK _).1)
    unfold cap
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx hK.le,
      mul_le_mul_of_nonneg_right hr' (Real.exp_nonneg x)]
  apply le_add_of_nonneg_of_le (cap_bound hK _).1
  unfold cap
  rw [Real.exp_neg,← mul_div_assoc,le_div_iff₀ (by positivity)]
  field_simp
  nlinarith only [h,mul_le_mul_of_nonneg_left hx hK.le]

theorem inc_ceiling {K : ℝ} (hK : 1 ≤ K) (x : ℝ) :
    inc (K^2) K x ≤ (2/K) * cap (K^4) (2*x) := by
  have hk : 0 < K := by linarith
  have h1 : inc (K^2) K x ≤ Real.exp x^2 / K := by
    have hh := (cap_bound (show 0 < K^2*K by positivity) x).2.2
    refine (sub_le_sub_left_or_right hh (cap K x)).trans ?_
    unfold cap
    field_simp
    nlinarith [Real.exp_pos x]
  have h2 : inc (K^2) K x ≤ K^3 := by
    have hh := (cap_bound (show 0 < K^2*K by positivity) x).2.1
    unfold inc
    linarith only [hh,(cap_bound hk x).1]
  rw [cap,two_mul,Real.exp_add,← sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K^4 by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.exp x))
  rw [show Real.exp x ^ 2 / K * K^4 = K^3 * Real.exp x^2 by field_simp] at h3
  rw [show 2/K*(K^4*Real.exp x^2) = 2*K^3*Real.exp x^2 by field_simp]
  linarith only [h3,h4]
where
  sub_le_sub_left_or_right {x y : ℝ} (hxy : x ≤ y) (z : ℝ) :
      x - z ≤ y - z := sub_le_sub hxy le_rfl

def major := 2*Real.exp 6 + 2
def small := 1/(8*major)

theorem major_ge : 2 ≤ major := by unfold major; linarith [Real.exp_pos 6]
theorem major_pos : 0 < major := by linarith [major_ge]
theorem small_pos : 0 < small := by unfold small; have := major_pos; positivity
theorem small_le : small ≤ 1 := by
  unfold small
  exact (div_le_one (by linarith [major_ge])).mpr (by linarith [major_ge])
theorem small_mul : small * major = 1/8 := by
  unfold small
  have := major_pos
  field_simp


theorem N_mult (a : ℝ) (v : V n) : N (fun i => a*v i) = |a| * N v := by
  simp only [N,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
theorem L_mult (a : ℝ) (v y : V n) : L (fun i => a*v i) y = a*L v y := by
  simp only [L,mul_assoc,Finset.mul_sum]

variable {f : Density (n+1)} {K η : ℝ} {d : V (n+1)}

def ready (K η : ℝ) (d : V n) : Prop :=
  0 < η ∧ η ≤ small/64 ∧ 1 ≤ K ∧ 2*major ≤ η*K ∧
    N d ≤ η / (6 * Real.exp 6 * Real.exp 6 * K^4)

theorem ready.controls (h : ready K η d) {p : ℝ} (hp : 0 < p) (hp' : p ≤ K^4) :
    2*p*N d ≤ η ∧ Real.exp 6 * (Real.exp 6 * p * (6*N d)) ≤ η := by
  obtain ⟨_,_,hK,_,hh⟩ := h
  have hk : 0 < K := by linarith
  have h1 := (le_div_iff₀ (by positivity)).mp hh
  have h2 : 6 * Real.exp 6 * Real.exp 6 * p * N d ≤ η := by
    have hN : 0 ≤ N d := Real.sqrt_nonneg _
    rw [mul_comm] at h1
    refine le_trans ?_ h1
    gcongr
  have h3 : 2 ≤ 6 * Real.exp 6 * Real.exp 6 := by
    nlinarith [Real.one_le_exp (show (0:ℝ) ≤ 6 by norm_num)]
  constructor
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hp.le)
      (show 0 ≤ N d from Real.sqrt_nonneg _)).trans h2
  linarith only [h2]

theorem ready.large (h : ready K η d) :
    K ≤ K^4 ∧ 1/K ≤ η ∧ 1 ≤ small*K := by
  obtain ⟨hη,hη',hK,hh,_⟩ := h
  have hk : 0 < K := by linarith
  exact ⟨le_self_pow₀ hK (by norm_num), (div_le_iff₀ hk).mpr (by linarith [major_ge]),
    by linarith only [mul_le_mul_of_nonneg_right hη' hk.le,hh,major_ge]⟩

theorem ready.avg_cap (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) {p : ℝ} (hp : 0 < p) (hp' : p ≤ K^4)
    {w : V (n+1)} (hw : N w ≤ 6) :
    avg f w (cap p) ≤ Real.exp (N w ^ 2 / 6) + η := by
  have h1 : Real.exp (N w ^ 2 / 6) ≤ Real.exp 6 :=
    Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ N w from Real.sqrt_nonneg _])
  refine (global_cap hf ho hp hd hw).trans ?_
  rw [mul_add, mul_one]
  have hn : 0 ≤ N d := Real.sqrt_nonneg _
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans
    (h.controls hp hp').2)

theorem ready.two_sided (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) {v : V n} (hv : N v ≤ 6) (i : Fin (n+1)) :
    small/4 ≤ avg f (embed i v) (cap K) := by
  have hk : 0 < K := by linarith [h.2.2.1]
  let w := embed i v
  let w' := fun j => -1 * w j
  have hw : N w' = N v := by unfold w'; rw [N_mult]; simp [w]
  have hu : avg f w' (cap K) ≤ major := by
    refine (h.avg_cap hf ho hd hk h.large.1 (hw.le.trans hv)).trans ?_
    have he : Real.exp (N w' ^ 2/6) ≤ Real.exp 6 :=
      Real.exp_le_exp.mpr (by rw [hw]; nlinarith [show 0 ≤ N v from Real.sqrt_nonneg _])
    unfold major
    linarith [h.2.1,small_le,Real.exp_pos 6]
  have hc := (cap_test hk).1
  have hi (u : V (n+1)) : Integrable (fun y => cap K (L u y)*f y) :=
    compact_int hf ho (by unfold L; fun_prop)
  have hh : small/2 ≤ avg f w (cap K) + small^2 * avg f w' (cap K) := by
    unfold avg
    rw [← integral_const_mul,← integral_add (hi w) ((hi w').const_mul _)]
    conv_lhs => rw [← mul_one (small/2),← hf.mass,← integral_const_mul]
    apply integral_mono (hf.integrable.const_mul _) ((hi w).add ((hi w').const_mul _))
    intro y
    unfold w'
    simp only [Pi.add_apply,L_mult]
    simp only [neg_one_mul,← mul_assoc (small^2),← add_mul]
    exact mul_le_mul_of_nonneg_right
      (cap_floor hk small_pos (small_le.trans h.2.2.1) h.large.2.2 _) (hf.nonneg _)
  change _ ≤ avg f w _
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg small),
    congrArg (fun y => small*y) small_mul,small_pos]

end Diagonal.Paths
