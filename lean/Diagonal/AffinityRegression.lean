-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityScalar
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

/-! The last regression argument of §5. The two rows of errors use
conditional densities of the original law, indexed by the deleted coordinate. -/

def average (f : Density n) (U : ℝ → ℝ) (j : Fin n) := ∫ x, U (x j) * f x

def mixed (f : Density n) (h U : ℝ → ℝ) (i j : Fin n) :=
  ∫ x, h (x i) * (U (x j) - average f U j) * f x

def errors (f : Density (n+1)) (U : ℝ → ℝ) (v : Fin (n+1) → Fin n → ℝ)
    (i : Fin (n+1)) (j : Fin n) (t : ℝ) :=
  average (cond f i t) U j - average f U (i.succAbove j) - v i j * (t - mean f i)

def energy (f : Density (n+1)) (U : ℝ → ℝ) (v : Fin (n+1) → Fin n → ℝ)
    (i : Fin (n+1)) (j : Fin n) :=
  ∫ t, marginal f i t * errors f U v i j t ^ 2

def rows (M : Fin (n+1) → Fin (n+1) → ℝ) := ∑ i, ∑ j : Fin n, M i (i.succAbove j) ^ 2

theorem rows_transpose (M : Fin (n+1) → Fin (n+1) → ℝ) :
    rows (fun i j => M j i) = rows M := by
  have he (G : Fin (n+1) → Fin (n+1) → ℝ) :
      rows G = ∑ i, ∑ j, if j = i then 0 else G i j ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succAbove (fun j => if j = i then 0 else G i j ^ 2) i]
    simp
  rw [he,he M,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h, eq_comm]

structure BoundedTest (h : ℝ → ℝ) (K : ℝ) : Prop where
  cont : Continuous h
  pos : 0 < K
  bdd : ∀ x, |x| ≤ 1 → |h x| ≤ K

theorem id_test : BoundedTest id 1 := ⟨continuous_id, one_pos, fun _ hx => hx⟩

variable {h U : ℝ → ℝ} {H K : ℝ}

theorem test_int {f : Density n} (hf : IsLaw f) (ho : OnCube f)
    (hh : BoundedTest h H) (i : Fin n) :
    Integrable (fun x => h (x i) * f x) := by
  refine (hf.integrable.const_mul H).mono'
    ((hh.cont.comp (continuous_apply i)).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q n
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg x)]
    exact mul_le_mul_of_nonneg_right (hh.bdd _ (hx i)) (hf.nonneg _)
  simp [ho _ hx]

theorem mixed_int {f : Density n} (hf : IsLaw f) (ho : OnCube f)
    (hh : BoundedTest h H) (hu : BoundedTest U K) (i j : Fin n) :
    Integrable (fun x => h (x i) * (U (x j) - average f U j) * f x) := by
  refine (hf.integrable.const_mul (H*(K+|average f U j|))).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((hh.cont.comp (continuous_apply i)).mul
      ((hu.cont.comp (continuous_apply j)).sub continuous_const)).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable
  by_cases hx : x ∈ Q n
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hf.nonneg x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hh.bdd _ (hx i))
      ((abs_sub _ _).trans (add_le_add_left (hu.bdd _ (hx j)) _)) (abs_nonneg _) hh.pos.le)
      (hf.nonneg _)
  simp [ho _ hx]

theorem mixed_integral {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    (hh : BoundedTest h H) (hu : BoundedTest U K) (i : Fin (n+1)) (j : Fin n) :
    Eval (fun t => h t * (average (cond f i t) U j - average f U (i.succAbove j)) *
      marginal f i t) (mixed f h U i (i.succAbove j)) := by
  let k := i.succAbove j
  let F := fun x : V (n+1) => h (x i) * (U (x k) - average f U k) * f x
  have hi : Integrable F := mixed_int hf ho hh hu i k
  have he : (fun t => ∫ y, sectionAt F i t y) =ᵐ[volume]
      (fun t => h t * (average (cond f i t) U j - average f U k) * marginal f i t) := by
    filter_upwards [((split_integrable_iff f i).mpr hf.integrable).prod_right_ae] with t ht
    rcases (marginal_nonneg hf i t).eq_or_lt with h0 | h0
    · have hz : sectionAt f i t =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => hf.nonneg _) ht).mp h0.symm
      rw [← h0, mul_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with y hy
      change f (i.insertNth t y) = 0 at hy
      simp [sectionAt,F,hy]
    obtain ⟨hg,hc⟩ := cond_law hf ho i t h0
    have hx : ∀ y, sectionAt F i t y = h t *
        (U (y j) * cond f i t y - average f U k * cond f i t y) * marginal f i t := by
      intro y
      simp only [F,k,sectionAt,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,cond,
        ite_eq_right h0.ne']
      field_simp
    simp only [hx, integral_mul_const, integral_const_mul, integral_sub (test_int hg hc hu j)
      (hg.integrable.const_mul _), hg.mass, mul_one, average]
  exact ⟨((split_integrable_iff F i).mpr hi).integral_prod_left.congr he,
    (integral_congr_ae he.symm).trans (integrate_split hi i).symm⟩

theorem mixed_diag {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    (hh : BoundedTest h H) (i : Fin (n+1)) :
    Eval (fun t => h t * (t - mean f i) * marginal f i t) (mixed f h id i i) := by
  let F := fun x : V (n+1) => h (x i) * (x i - mean f i) * f x
  have hi : Integrable F := mixed_int hf ho hh id_test i i
  have he : (fun t => ∫ y, sectionAt F i t y) =
      (fun t => h t * (t - mean f i) * marginal f i t) := by
    ext t
    simp [sectionAt,F,integral_const_mul,marginal]
  rw [← he]
  exact ⟨((split_integrable_iff F i).mpr hi).integral_prod_left,(integrate_split hi i).symm⟩


/-- L² regression estimate of §5 for one of the two test functions. -/
def Regression (f : Density (n+1)) (U : ℝ → ℝ) (v : Fin (n+1) → Fin n → ℝ)
    (R : ℝ) : Prop :=
  (∀ i j, Integrable (fun t => marginal f i t * errors f U v i j t ^ 2)) ∧
    (∑ i, ∑ j, energy f U v i j) ≤ R

theorem regression_cost {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    (hh : BoundedTest h H) (hu : BoundedTest U K)
    {v : Fin (n+1) → Fin n → ℝ} {R : ℝ} (hv : Regression f U v R)
    (i : Fin (n+1)) (j : Fin n) :
    (mixed f h U i (i.succAbove j) - v i j * mixed f h id i i)^2 ≤ H^2 * energy f U v i j := by
  let D := mixed f h U i (i.succAbove j) - v i j * mixed f h id i i
  have he : Eval (fun t => h t * errors f U v i j t * marginal f i t) D := by
    convert (mixed_integral hf ho hh hu i j).add ((mixed_diag hf ho hh i).mul (-v i j)) using 1
    · ext t
      unfold errors
      ring
    unfold D
    ring
  have ha : Eval (marginal f i) 1 := ⟨marginal_integrable hf i, marginal_mass hf i⟩
  have hb : Eval (fun t => marginal f i t * errors f U v i j t ^ 2) (energy f U v i j) :=
    ⟨hv.1 i j,rfl⟩
  have hl := he.mul (2*D)
  have hr := (ha.mul (D^2)).add (hb.mul (H^2))
  have hle : 2*D*D ≤ D^2*1 + H^2 * energy f U v i j := by
    rw [← hl.2, ← hr.2]
    apply integral_mono hl.1 hr.1
    intro t
    rcases (marginal_nonneg hf i t).eq_or_lt with h0 | h0
    · simp [← h0]
    have ht : |t| ≤ 1 := by
      by_contra hn
      have hz := marginal_line ho i t
      simp [line, hn] at hz
      linarith
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hh.bdd _ ht) 2
    rw [sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (errors f U v i j t))
    have h3 := sq_nonneg (D - h t * errors f U v i j t)
    linarith only [mul_nonneg h0.le h3, mul_le_mul_of_nonneg_left h2 h0.le]
  change D^2 ≤ _
  linarith only [hle]

theorem slope_cost {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    (hh : BoundedTest h H) (hu : BoundedTest U K)
    {v : Fin (n+1) → Fin n → ℝ} {R : ℝ} (hv : Regression f U v R)
    (hd : ∀ i, 1/6 ≤ mixed f h id i i) :
    (∑ i, ∑ j, v i j ^ 2) ≤ 72 * (rows (mixed f h U) + H^2 * R) := by
  have h1 (i) (j) : v i j ^ 2 ≤ 72 * (mixed f h U i (i.succAbove j) ^ 2 +
      H^2 * energy f U v i j) := by
    have h2 := regression_cost hf ho hh hu hv i j
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hd i) 2) (sq_nonneg (v i j))
    linarith only [h2,h3,sq_nonneg (2*mixed f h U i (i.succAbove j) - v i j * mixed f h id i i)]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, rows]
  linarith only [mul_le_mul_of_nonneg_left hv.2 (sq_nonneg H)]

theorem drift_cost {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    {v : Fin (n+1) → Fin n → ℝ} {R : ℝ} (hv : Regression f id v R) :
    (∑ i, meanDrift f i) ≤ 2 * R + 8 * (∑ i, ∑ j, v i j ^ 2) := by
  have h1 (i) (j) : (∫ t, drift f i j t) ≤ 2*energy f id v i j + 8*v i j ^ 2 := by
    have ha : Eval (marginal f i) 1 := ⟨marginal_integrable hf i, marginal_mass hf i⟩
    have hb : Eval (fun t => marginal f i t * errors f id v i j t ^ 2) (energy f id v i j) :=
      ⟨hv.1 i j,rfl⟩
    have hr := (hb.mul 2).add (ha.mul (8*v i j ^ 2))
    rw [← mul_one (8*v i j ^ 2), ← hr.2]
    apply integral_mono (drift_int hf ho i j) hr.1
    intro t
    rcases (marginal_nonneg hf i t).eq_or_lt with h0 | h0
    · simp [drift,← h0]
    have ht : |t| ≤ 1 := by
      by_contra hn
      have hz := marginal_line ho i t
      simp [line,hn] at hz
      linarith
    have h2 : |t - mean f i| ≤ 2 := by linarith [abs_sub t (mean f i), mean_abs hf ho i]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    unfold drift
    have he : errors f id v i j t = mean (cond f i t) j - mean f (i.succAbove j) -
      v i j * (t - mean f i) := rfl
    dsimp only
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg h0.le (sq_nonneg (v i j))),
      mul_nonneg h0.le (sq_nonneg (mean (cond f i t) j - mean f (i.succAbove j) -
        2*v i j * (t-mean f i)))]
  unfold meanDrift
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [hv.2]


def testSlope (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) (j : Fin n) :=
  mixed f h id (i.succAbove j) i / cov f i i

theorem transpose_cost {f : Density (n+1)} {B κ : ℝ} (hf : IsLaw f) (ho : OnCube f)
    (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B) (hz : z B f ≤ 1/4) (h : ℝ → ℝ) :
    rows (mixed f h id) ≤ ∑ i, ∑ j, testSlope f h i j ^ 2 := by
  rw [← rows_transpose]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 := (zi_bounds hs hk hb hf ho i).2.trans hz
  unfold zi at h1
  have h0 : 0 < cov f i i := by nlinarith [sq_nonneg (mean f i)]
  have h2 : cov f i i ≤ 1 := by nlinarith [hs f hf ho i,sq_nonneg (mean f i)]
  unfold testSlope
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0.le h2)

theorem drift_from_tests {f : Density (n+1)} {B κ R T : ℝ}
    (hf : IsLaw f) (ho : OnCube f) (hs : Scalar κ) (hk : 0 < κ)
    (hb : 4 ≤ B) (hz : z B f ≤ 1/4)
    (hh : BoundedTest h H) (hd : ∀ i, 1/6 ≤ mixed f h id i i)
    {v : Fin (n+1) → Fin n → ℝ} (hv : Regression f id v R)
    (hw : Regression f h (testSlope f h) R) (ht : rows (mixed f h h) ≤ T) :
    (∑ i, meanDrift f i) ≤ 2*R + 576 * (72 * (T + H^2 * R) + H^2 * R) := by
  linarith only [drift_cost hf ho hv, slope_cost hf ho hh id_test hv hd,
    transpose_cost hf ho hs hk hb hz h, slope_cost hf ho hh hh hw hd, ht]

/-- The diagonal multiplier stays away from zero, uniformly over coordinates.
The error from the mean and the error from the marginal cost at most H*s each. -/
theorem diagonal_lower {f : Density (n+1)} {B κ s : ℝ}
    (hf : IsLaw f) (ho : OnCube f) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hh : BoundedTest h H) (h0 : 0 < s) (hs1 : H*s ≤ 1/12)
    (hn : Eval (fun t => h t * t * line t) (1/3))
    (hz : z B f ≤ s^2) (hu : Flat f s) (i : Fin (n+1)) : 1/6 ≤ mixed f h id i i := by
  have hH := hh.pos
  have hm : |mean f i| ≤ s := by
    refine (abs_le_meanNorm _ _).trans ?_
    nlinarith [mean_sq_le_z hs hk hb hf ho]
  have ha : Eval (marginal f i) 1 := ⟨marginal_integrable hf i, marginal_mass hf i⟩
  have hl : Eval line 1 := ⟨line_integrable, line_mass⟩
  have hr := ((mixed_diag hf ho hh i).add (ha.mul (H*s))).add (hl.mul (H*s))
  have he : 1/3 ≤ mixed f h id i i + H*s*1 + H*s*1 := by
    rw [← hn.2, ← hr.2]
    apply integral_mono_ae hn.1 hr.1
    filter_upwards [hu i] with t ht
    by_cases ht' : |t| ≤ 1
    · have hp := marginal_nonneg hf i t
      have hl0 : 0 ≤ line t := by simp [line,ht']
      have h1 : h t * mean f i ≤ H*s := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        exact mul_le_mul (hh.bdd _ ht') hm (abs_nonneg _) hH.le
      have h2 : -(H*s) ≤ h t * t * shift f i t := by
        refine (abs_le.mp ?_).1
        rw [abs_mul, abs_mul]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ht').trans (hh.bdd _ ht'))
          (ht ht') (abs_nonneg _) hH.le
      have he : line t * shift f i t = marginal f i t - line t := by
        rw [shift, mul_sub, marginal_line ho, mul_one]
      have h3 := mul_le_mul_of_nonneg_left h2 hl0
      rw [mul_left_comm (line t) (h t*t), he] at h3
      linarith only [h3,mul_le_mul_of_nonneg_right h1 hp]
    have hz' := marginal_line ho i t
    simp [line,ht'] at hz'
    simp [line,ht',← hz']
  linarith


def raw (f : Density n) (h : ℝ → ℝ) (i j : Fin n) :=
  ∫ x, h (x i) * h (x j) * f x

theorem mixed_eq {f : Density n} (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (i j : Fin n) : mixed f h h i j = raw f h i j - average f h i * average f h j := by
  have hi := mixed_int hf ho hh hh i j
  have hj := (test_int hf ho hh i).mul_const (average f h j)
  have he : ∀ x, h (x i) * h (x j) * f x =
      h (x i) * (h (x j) - average f h j) * f x + h (x i) * f x * average f h j :=
    fun _ => by ring
  simp only [raw, he]
  rw [integral_add hi hj, integral_mul_const]
  change mixed f h h i j = mixed f h h i j + average f h i * average f h j - _
  ring

theorem rows_mean {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H) :
    rows (mixed f h h) ≤ 2*rows (raw f h) + 2*(∑ i, average f h i ^ 2)^2 := by
  have h1 (i j) : (mixed f h h i (i.succAbove j))^2 ≤ 2 * (raw f h i (i.succAbove j))^2 +
      2 * (average f h i ^ 2 * average f h (i.succAbove j)^2) := by
    rw [mixed_eq hf ho hh]
    linarith only [sq_nonneg (raw f h i (i.succAbove j) + average f h i * average f h (i.succAbove j))]
  have h2 (i : Fin (n+1)) : (∑ j, average f h (i.succAbove j) ^ 2) ≤
      ∑ j, average f h j ^ 2 := by
    rw [Fin.sum_univ_succAbove (fun j => average f h j ^ 2) i]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h3 : (∑ i, average f h i ^ 2 * ∑ j, average f h (i.succAbove j) ^ 2) ≤
      (∑ j, average f h j ^ 2)^2 := by
    rw [sq (∑ j, average f h j ^ 2), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg _)
  unfold rows
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [h3]

/-- Consequences of Lemma 5.1. The off-diagonal reference entries vanish by oddness. -/
def TestEstimates (B : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f (1/2) → z B f ≤ d →
      (∑ i, (average f h i - mean f i)^2) ≤ (C * z B f)^2 ∧
        rows (raw f h) ≤ (C * z B f)^2

theorem test_covariances {B κ : ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hh : BoundedTest h H) (ht : TestEstimates B h) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      rows (mixed f h h) ≤ η * z B f := by
  obtain ⟨d,C,hd,hC,he⟩ := ht
  let A := 2*(C^2+1)
  let D := 2*C^2 + 2*A^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min (1/8) (min d (η/D)), by positivity, ?_⟩
  intro m f hf ho hu
  have hz := hu.1
  have hz' : z B f ≤ 1/8 := hz.trans (min_le_left _ _)
  have hz0 := z_nonneg hs hk hb hf ho
  obtain ⟨hm,hr⟩ := he f hf ho (pair_small hf ho hs hk hb (min_le_left _ _) hu)
    (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h1 : (∑ i, average f h i^2) ≤ A * z B f := by
    have h2 := mean_sq_le_z hs hk hb hf ho
    rw [meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    have h3 (i) : average f h i ^ 2 ≤ 2*(average f h i - mean f i)^2 + 2*mean f i^2 := by
      linarith only [sq_nonneg (average f h i - 2*mean f i)]
    refine le_trans (Finset.sum_le_sum fun i _ => h3 i) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (show (z B f)^2 ≤ z B f by nlinarith) (sq_nonneg C)
    unfold A
    linarith only [h4,h2,hm]
  have h5 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 2
  have h6 := (le_div_iff₀' hD).mp (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))
  unfold D at h6
  linarith only [rows_mean hf ho hh, hr, h5, mul_le_mul_of_nonneg_right h6 hz0]


/-- The local midpoint argument of §5 supplies these two L² fits under
the marginal laws. The second uses the least-squares slope. -/
def Fits (B : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      (∃ v, Regression f id v (ε * z B f)) ∧ Regression f h (testSlope f h) (ε * z B f)

theorem mean_control {B κ : ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hh : BoundedTest h H) (hn : Eval (fun t => h t * t * line t) (1/3))
    (ht : TestEstimates B h) (hr : Fits B h) : MeanControl B := by
  intro η hη
  let C := 2 + 576 * (72 * (1 + H^2) + H^2)
  have hC : 0 < C := by unfold C; positivity
  let ε := η/C
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨s₁,h₁,he₁⟩ := test_covariances hs hk hb hh ht hε
  obtain ⟨s₂,h₂,he₂⟩ := hr ε hε
  have hH := hh.pos
  let t := min (1/2) (1/12/H)
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : H*t ≤ 1/12 := (le_div_iff₀' hH).mp (min_le_right _ _)
  refine ⟨min (t^2) (min s₁ s₂),by positivity,?_⟩
  intro m f hf ho hu
  obtain ⟨⟨v,hv⟩,hw⟩ := he₂ f hf ho (hu.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have he := he₁ f hf ho (hu.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hz := hu.1.trans (min_le_left _ _)
  have hd := diagonal_lower hf ho hs hk hb hh ht0 ht2 hn hz
    (hu.mono (show min (t^2) (min s₁ s₂) ≤ t from
      (min_le_left _ _).trans (by nlinarith))).2.2
  refine (drift_from_tests hf ho hs hk hb (by nlinarith) hh hd hv hw he).trans ?_
  have heq : C*ε = η := mul_div_cancel₀ _ hC.ne'
  unfold C at heq
  exact le_of_eq (by linarith only [congrArg (fun a => a*z B f) heq])

end Affinity
end Diagonal

