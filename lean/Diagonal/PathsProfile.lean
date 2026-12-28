-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsAnchors
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

variable {f : Density (n+1)} {K η : ℝ} {d : V (n+1)}

theorem ready.anchor (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 6)
    {t : ℝ} (ht : |t| ≤ 1/2) {p : ℝ} (hp : 0 < p) (hp' : p ≤ K^4) :
    |2 * profile f i v (cap p) t - avg f (embed i v) (cap p)| ≤ η :=
  (anchor_error hf ho hp hd i hv ht).trans (h.controls hp hp').1

theorem ready.inc_prev (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 3)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    η ≤ profile f i v (inc (K^2) (1/K)) t := by
  have hk : 0 < K := by linarith [h.2.2.1]
  have hk' : 1/K ≤ K^4 := (div_le_self zero_le_one h.2.2.1).trans
    (h.2.2.1.trans h.large.1)
  have hh : avg f (embed i v) (cap (1/K)) ≤ 1/K := by
    have hc := (cap_test (show 0 < 1/K by positivity)).1
    refine (avg_le hf ho hc (continuous_const (y := 1/K))
      (fun y => (cap_bound (by positivity) y).2.1) _).trans ?_
    simp [avg,integral_const_mul,hf.mass]
  have hv' : N v ≤ 6 := by linarith
  have h1 := (abs_le.mp (h.anchor hf ho hd i hv' ht (by positivity) hk')).2
  have h2 := (abs_le.mp (h.anchor hf ho hd i hv' ht hk h.large.1)).1
  rw [profile_sub hf ho i t v (one_le_pow₀ h.2.2.1) (by positivity),
    show K^2 * (1/K) = K by field_simp]
  linarith only [h.2.1,h.1,h.large.2.1,h.two_sided hf ho hd hv' i,h1,h2,hh]

theorem ready.inc_next (h : ready K η d) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 3)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    2 * profile f i v (inc (K^2) K) t ≤ η := by
  have hk : 0 < K := by linarith [h.2.2.1]
  let u : V n := fun j => 2 * v j
  have hu : N u ≤ 6 := by simp only [u,N_mult,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hm : 2 * profile f i u (cap (K^4)) t ≤ major := by
    have he := (abs_le.mp (h.anchor hf ho hd i hu ht (by positivity) le_rfl)).2
    have ha := h.avg_cap hf ho hd (show 0 < K^4 by positivity) le_rfl
      (show N (embed i u) ≤ 6 by simpa)
    rw [embed_N] at ha
    have h1 : Real.exp (N u ^ 2 / 6) ≤ Real.exp 6 :=
      Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ N u from Real.sqrt_nonneg _])
    unfold major
    linarith [h.2.1,small_le,Real.exp_pos 6]
  have h1 : profile f i v (inc (K^2) K) t ≤ 2/K * profile f i u (cap (K^4)) t := by
    have hc := inc_cont (show 1 ≤ K^2 from one_le_pow₀ h.2.2.1) hk
    have hc' := (cap_test (show 0 < K^4 by positivity)).1
    unfold profile
    rw [← integral_const_mul]
    apply integral_mono (section_int hf ho i t (by unfold L; fun_prop))
      ((section_int hf ho i t (by unfold L; fun_prop)).const_mul _)
    intro y
    simp only [u,L_mult,← mul_assoc (2/K)]
    exact mul_le_mul_of_nonneg_right (inc_ceiling h.2.2.1 _) (hf.nonneg _)
  have h2 : 2/K * major ≤ η := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk]
    exact h.2.2.2.1
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hm (show 0 ≤ 2/K by positivity)]

theorem ready.section (h : ready K η d) (hP : Prekopa) (hf : IsLaw f) (ho : OnCube f)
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
  have h2 := uncap hP hf ho i t v (show 1 < K^2 by nlinarith)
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

theorem ready.pointwise (h : ready K η d) (hP : Prekopa) (hf : IsLaw f) (ho : OnCube f)
    (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 3) (t : ℝ) :
    2 * profile f i v Real.exp t ≤ Real.exp (N v ^ 2 / 6) + 22*η := by
  by_cases ht : |t| ≤ 1
  · let a := avg f (embed i v) (cap K)
    let g := profile f i v Real.exp
    have hc : Continuous (fun y => Real.exp (L v y)) := by unfold L; fun_prop
    have hm : g t * g 0 ≤ g (t/2) ^ 2 := by
      simpa only [g,profile,add_zero] using hP f hf ho i t 0 _ _ _ hc hc hc
        (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
        (fun x y => (exp_mid v x y).ge)
    have hv' : N v ≤ 6 := by linarith
    have h0 : a - 3*η ≤ 2*g 0 := by
      have := (abs_le.mp (h.section hP hf ho hd i hv (show |(0:ℝ)| ≤ 1/2 by norm_num))).1
      unfold a g
      linarith
    have h1 : 2*g (t/2) ≤ a + 3*η := by
      have := (abs_le.mp (h.section hP hf ho hd i hv (show |t/2| ≤ 1/2 by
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

def Vanishing (B ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∃ d, Oscillation f d ∧ N d ≤ ε

theorem profile_of_vanishing {B ρ : ℝ} (hP : Prekopa) (hv : Vanishing B ρ) :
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
  refine (hr.pointwise hP hf ho hd i hw t).trans ?_
  linarith only [he', mul_le_mul_of_nonneg_left
    (Real.one_le_exp (show 0 ≤ N v ^ 2/6 by positivity)) he.le]

end Diagonal.Paths
