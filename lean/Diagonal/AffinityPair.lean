-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityTail
public import Diagonal.Box
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

/-- Domination of each two-coordinate projection against bounded tests.
The indices may coincide, so one-dimensional projections are included. -/
def Dom2 (F : Density n) (a : ℝ) : Prop :=
  ∀ (j k : Fin n) (W : Density n),
    (∀ x y, x j = y j → x k = y k → W x = W y) →
    Measurable W → (∀ x ∈ Q n, 0 ≤ W x ∧ W x ≤ 2) →
      (∫ x, W x * F x) ≤ a * ∫ x, W x * cube n x

/-- The uniform upper bounds and covariance conclusion of Lemma 2.2.
The last part tests the triple marginal on the other two coordinates. -/
def FlatProjections (B ρ : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      Off f e ∧ ∀ i, ∀ᵐ t, |t| ≤ 1 →
        2 * marginal f i t ≤ 1+e ∧ Dom2 (sectionAt f i t) ((1+e)/2)

def cross (f : Density n) (i j : Fin n) : ℝ := ∫ x, x i * x j * f x

theorem cross_int {f : Density n} (hf : IsLaw f) (hc : OnCube f) (i j : Fin n) :
    Integrable (fun x => x i * x j * f x) := by
  refine hf.integrable.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable
  by_cases hx : x ∈ Q n
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf.nonneg x)]
    exact mul_le_of_le_one_left (hf.nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (hx j))
  simp [hc x hx]

theorem cross_cov {f : Density n} (hf : IsLaw f) (hc : OnCube f) (i j : Fin n) :
    cov f i j = cross f i j - mean f i * mean f j := by
  have he : ∀ x, (x i - mean f i) * (x j - mean f j) * f x =
      (x i * x j * f x + (mean f i * mean f j) * f x) -
        (mean f i * (x j * f x) + mean f j * (x i * f x)) := fun x => by ring
  have hm (k : Fin n) : Integrable (fun x => x k * f x) := by
    simpa using moment_int hf hc k 1
  have h1 : Integrable (fun x => x i * x j * f x + (mean f i * mean f j) * f x) :=
    (cross_int hf hc i j).add (hf.integrable.const_mul _)
  have h2 : Integrable (fun x => mean f i * (x j * f x) + mean f j * (x i * f x)) :=
    ((hm j).const_mul _).add ((hm i).const_mul _)
  simp only [cov, Matrix.of_apply, Pi.sub_apply, he]
  rw [integral_sub h1 h2, integral_add (cross_int hf hc i j) (hf.integrable.const_mul _),
    integral_add ((hm j).const_mul _) ((hm i).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hf.mass]
  unfold mean cross
  ring

theorem test_diff {f : Density n} {e : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (hd : Dom2 f (1+e)) (j k : Fin n) (W : Density n)
    (hdep : ∀ x y, x j = y j → x k = y k → W x = W y)
    (hw : Measurable W) (hb : ∀ x ∈ Q n, |W x| ≤ 1) :
    |(∫ x, W x * f x) - ∫ x, W x * cube n x| ≤ 2*e := by
  have hint {g : Density n} (hg : IsLaw g) (ho : OnCube g) :
      Integrable (fun x => W x * g x) := by
    refine hg.integrable.mono' (hw.aestronglyMeasurable.mul hg.integrable.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Q n
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x)]
      exact mul_le_of_le_one_left (hg.nonneg _) (hb _ hx)
    simp [ho _ hx]
  have h1 := hint hf hc
  have h2 := hint (cube_isLaw n) cube_off_Q
  have hp := hd j k (fun x => 1 + W x) (fun x y a b => by rw [hdep x y a b])
    (measurable_const.add hw) (fun x hx => by
      obtain ⟨ha,hb'⟩ := abs_le.mp (hb x hx)
      constructor <;> linarith)
  have hm := hd j k (fun x => 1 - W x) (fun x y a b => by rw [hdep x y a b])
    (measurable_const.sub hw) (fun x hx => by
      obtain ⟨ha,hb'⟩ := abs_le.mp (hb x hx)
      constructor <;> linarith)
  simp only [add_mul, sub_mul, one_mul, integral_add hf.integrable h1, integral_sub hf.integrable h1,
    integral_add (cube_integrable n) h2, integral_sub (cube_integrable n) h2, hf.mass, cube_mass] at hp hm
  have he : 0 ≤ e := by linarith only [hp,hm]
  have h3 : |∫ x, W x * cube n x| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) (le_trans
      (integral_mono h2.norm (cube_integrable n) ?_) (cube_mass n).le)
    intro x
    change ‖W x * cube n x‖ ≤ _
    by_cases hx : x ∈ Q n
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cube_nonneg x)]
      exact mul_le_of_le_one_left (cube_nonneg _) (hb _ hx)
    simp [cube_off_Q (n := n) _ hx]
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith


theorem pair_of_diag {f : Density n} {ρ : ℝ} (hr : 0 ≤ ρ)
    (h1 : ∀ i, 1/4 ≤ cov f i i) (h2 : Off f (ρ/4)) : Pair f ρ := by
  intro i j hij
  refine (h2 i j hij).trans ?_
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hr
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (h1 i) (h1 j) (by norm_num) (by linarith [h1 i])

theorem cov_dom {f : Density n} {e : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (hd : Dom2 f (1+e)) (j k : Fin n) :
    |cov f j k - cov (cube n) j k| ≤ 4*e := by
  have h1 : |mean f j| ≤ 2*e := by
    have h := test_diff hf hc hd j j (fun x => x j) (fun _ _ h _ => h)
      (measurable_pi_apply j) (fun _ h => h j)
    change |mean f j - mean (cube n) j| ≤ _ at h
    simpa only [show mean (cube n) = 0 from cube_centered n, Pi.zero_apply, sub_zero] using h
  have h2 : |cross f j k - cross (cube n) j k| ≤ 2*e :=
    test_diff hf hc hd j k (fun x => x j * x k) (fun x y a b => by rw [a,b])
      (by fun_prop) (fun x hx => by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hx j)).trans (hx k))
  rw [cross_cov hf hc, cross_cov (cube_isLaw n) cube_off_Q, show mean (cube n) = 0 from
    cube_centered n]
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  rw [sub_right_comm]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul]
  linarith only [h1, h2, mul_le_of_le_one_right (abs_nonneg (mean f j)) (mean_abs hf hc k)]

theorem pair_dom {f : Density n} {e ρ : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (hr : 0 < ρ) (he : e ≤ 1/48) (he' : e ≤ ρ/16) (hd : Dom2 f (1+e)) : Pair f ρ := by
  refine pair_of_diag hr.le ?_ ?_
  · intro i
    have h := cov_dom hf hc hd i i
    rw [cube_cov, Matrix.diagonal_apply_eq, abs_le] at h
    linarith
  intro i j hij
  have h := cov_dom hf hc hd i j
  rw [cube_cov, Matrix.diagonal_apply_ne _ hij, sub_zero] at h
  linarith

theorem pair_small {B κ s : ℝ} {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B) (hs1 : s ≤ 1/8) (h : Small B s f) :
    Pair f (1/2) := by
  refine pair_of_diag (by norm_num) ?_ (fun i j hij => (h.2.1 i j hij).trans (by linarith))
  intro i
  have hi : ∀ j, 0 ≤ zi B f j := by
    intro j
    unfold zi
    nlinarith [hs f hf hc j, sq_nonneg (mean f j)]
  have hh : zi B f i ≤ z B f :=
    Finset.single_le_sum (f := zi B f) (fun j _ => hi j) (Finset.mem_univ i)
  unfold zi at hh
  nlinarith [h.1, sq_nonneg (mean f i)]

theorem dom_cond {f : Density (n+1)} {i : Fin (n+1)} {t s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1/2) (hp : 0 < marginal f i t) (hl : |shift f i t| ≤ s)
    (hd : Dom2 (sectionAt f i t) ((1+s)/2)) : Dom2 (cond f i t) (1+4*s) := by
  intro j k W hdep hw hb
  have h := hd j k W hdep hw hb
  have h0 : 0 ≤ ∫ y, W y * cube n y := by
    refine integral_nonneg fun y => ?_
    by_cases hy : y ∈ Q n
    · exact mul_nonneg (hb y hy).1 (cube_nonneg _)
    simp [cube_off_Q (n := n) _ hy]
  have hh : (1+s)/2 ≤ marginal f i t * (1+4*s) := by
    unfold shift at hl
    rw [abs_le] at hl
    nlinarith
  simp only [cond, ite_eq_right hp.ne', ← mul_div_assoc, integral_div]
  rw [div_le_iff₀' hp, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hh h0)

theorem slice_control {B κ ρ : ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hr : 0 < ρ) (hflat : FlatProjections B (1/2)) : SliceControl B ρ := by
  let s := min (1/192) (ρ/64)
  have h0 : 0 < s := by unfold s; positivity
  have h1 : s ≤ 1/192 := min_le_left _ _
  have h2 : s ≤ ρ/64 := min_le_right _ _
  obtain ⟨d,hd,hf⟩ := hflat s h0
  refine ⟨min s d, by positivity, ?_⟩
  intro m f hg hc hu i
  have hu' := hu.mono (min_le_left s d)
  have hd' := hf f hg hc (pair_small hg hc hs hk hb (by linarith) hu')
    (hu.1.trans (min_le_right _ _))
  filter_upwards [hd'.2 i, hu'.2.2 i] with t ht ht'
  intro hp
  have hit : |t| ≤ 1 := by
    by_contra hn
    have hz := marginal_line hc i t
    simp [line, hn] at hz
    linarith
  obtain ⟨ha,hb'⟩ := cond_law hg hc i t hp
  exact pair_dom ha hb' hr (by linarith : 4*s ≤ 1/48) (by linarith)
    (dom_cond h0 (by linarith) hp (ht' hit) (ht hit).2)

end Affinity
end Diagonal

