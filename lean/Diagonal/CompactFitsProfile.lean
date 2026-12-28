-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsFactors

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.CompactFits.Profile
open Affinity Paths

variable {n : ℕ} {f : Density (n+1)}

/-! Specialize the §4 uncapping and profile proofs from PathsUncap
and PathsProfile to the two families of log-concave weights. -/

theorem inc_compare (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1))
    (t : ℝ) (v : V n) {p q : ℝ} (hq : 1 < q) (hp : 0 < p) :
    profile f i v (inc q p) t * profile f i v (inc q (q*(q*p))) t ≤
      profile f i v (inc q (q*p)) t ^ 2 := by
  have hq' : 0 < q := by linarith
  have h1 : 0 < q*p := by positivity
  have h2 : 0 < q*(q*p) := by positivity
  have he := compare hf ho i t t v (inc_weight hq hp) (inc_weight hq h2)
    (inc_weight hq h1) (fun x y => inc_mid hq.le hp h2 h1 (by ring) (exp_mid v x y).symm)
  rwa [show (t+t)/2 = t by ring] at he


theorem uncap_exp (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1))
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
    exact inc_compare hf ho i t v hq (hu k)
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

variable {K η : ℝ} {d : V (n+1)}

theorem section_bound (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 3)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    |2 * profile f i v Real.exp t - avg f (embed i v) (cap K)| ≤ 3*η := by
  have hk : 0 < K := by linarith [h.2.2.1]
  have hK : 1 < K := by
    have hh := h.2.2.2.1
    by_contra! hl
    linarith only [h.2.1,small_le,major_ge,hh,mul_le_of_le_one_right h.1.le hl]
  have he := h.inc_next hf ho hd i hv ht
  have h1 : K^2 * (1/K) = K := by field_simp
  have h2 := uncap_exp hf ho i t v (show 1 < K^2 by nlinarith)
    (show 0 < 1/K by positivity) (by rw [h1]; exact he.trans (h.inc_prev hf ho hd i hv ht))
  rw [h1] at h2
  have h3 : profile f i v (cap K) t ≤ profile f i v Real.exp t := by
    have hc := (cap_test hk).1
    apply integral_mono (section_int hf ho i t (by unfold L; fun_prop))
      (section_int hf ho i t (by unfold L; fun_prop))
    exact fun y => mul_le_mul_of_nonneg_right (cap_bound hk _).2.2 (hf.nonneg _)
  have hh := abs_le.mp (h.anchor hf ho hd i (hv.trans (by norm_num : (3:ℝ) ≤ 6)) ht hk h.large.1)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,h.1,he,h2,h3]

theorem pointwise (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 3) (t : ℝ) :
    2 * profile f i v Real.exp t ≤ Real.exp (N v ^ 2 / 6) + 22*η := by
  by_cases ht : |t| ≤ 1
  · let a := avg f (embed i v) (cap K)
    let g := profile f i v Real.exp
    have hm : g t * g 0 ≤ g (t/2) ^ 2 := by
      simpa only [g,add_zero] using compare hf ho i t 0 v exp_weight exp_weight exp_weight
        (fun x y => (exp_mid v x y).ge)
    have hv' : N v ≤ 6 := by linarith
    have h0 : a - 3*η ≤ 2*g 0 := by
      have := (abs_le.mp (section_bound h hf ho hd i hv (show |(0:ℝ)| ≤ 1/2 by norm_num))).1
      unfold a g
      linarith
    have h1 : 2*g (t/2) ≤ a + 3*η := by
      have := (abs_le.mp (section_bound h hf ho hd i hv (show |t/2| ≤ 1/2 by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith))).2
      unfold a g
      linarith
    have ha : 6*η ≤ a := by
      unfold a
      linarith only [h.1,h.2.1,h.two_sided hf ho hd hv' i]
    have hg (s : ℝ) : 0 ≤ g s :=
      integral_nonneg fun y => mul_nonneg (Real.exp_nonneg _) (hf.nonneg _)
    have hu : 2*g t ≤ a+21*η := by
      apply le_of_mul_le_mul_right _ (show 0 < a-3*η by linarith [h.1])
      linarith only [mul_le_mul_of_nonneg_left h0 (hg t),hm,
        pow_le_pow_left₀ (show 0 ≤ 2*g (t/2) by linarith [hg (t/2)]) h1 2,
        mul_le_mul_of_nonneg_right ha h.1.le]
    have hk : 0 < K := by linarith [h.2.2.1]
    have h2 := h.avg_cap hf ho hd hk h.large.1 (show N (embed i v) ≤ 6 by simpa)
    rw [embed_N] at h2
    change 2*g t ≤ _
    unfold a at hu
    linarith only [hu,h2]
  have hz : ∀ y, sectionAt f i t y = 0 :=
    fun y => ho _ (fun hx => ht (by simpa using hx i))
  have := h.1
  simp only [profile,hz,mul_zero,integral_zero]
  positivity

theorem profile_bound {B ρ : ℝ} (hv : Vanishing B ρ) :
    ProfileEstimate B ρ := by
  intro e he
  let η := min (small/64) (e/22)
  have hη : 0 < η := by unfold η; have := small_pos; positivity
  let K := max 1 (2*major/η)
  have hk : 1 ≤ K := le_max_left _ _
  have hk0 : 0 < K := by linarith
  have hK : 2*major ≤ η*K := (div_le_iff₀' hη).mp (le_max_right _ _)
  obtain ⟨δ,hδ,hh⟩ := hv (η / (6 * Real.exp 6 * Real.exp 6 * K^4)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro m f hf ho hp hz i
  obtain ⟨d,hd,hN⟩ := hh f hf ho hp hz
  have hr : ready K η d := ⟨hη,min_le_left _ _,hk,hK,hN⟩
  filter_upwards with t
  intro v hw
  have he' : η ≤ e/22 := min_le_right _ _
  refine (pointwise hr hf ho hd i hw t).trans ?_
  linarith only [he', mul_le_mul_of_nonneg_left
    (Real.one_le_exp (show 0 ≤ N v ^ 2/6 by positivity)) he.le]

theorem moments {B C ρ P : ℝ} (hb : 4 ≤ B) (hc : PathInputs C)
    (hp : Poincare P) (hf : FlatProjections B ρ) : ProfileEstimate B ρ :=
  profile_bound (vanish hc (CompactTests.FromPaths.localInputs (with_test hb hc hp hf)))

end Diagonal.CompactFits.Profile
