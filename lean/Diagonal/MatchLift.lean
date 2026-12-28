-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Frames
public import Diagonal.MatchEstimates
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

/-- W on the positive set of f, extended by a finite measurable value off it. -/
structure Potential {n : ℕ} (f : Density n) where
  W : Density n
  M : ℝ
  pos : 0 < M
  law : IsLaw f
  meas : Measurable W
  wpos : ∀ x, 0 < f x → 0 ≤ W x
  minimum : ∃ z, 0 < f z ∧ W z = 0
  rep : ∀ x, 0 < f x → Real.exp (-W x) = M * f x
  first : Integrable fun x => W x * f x
  second : Integrable fun x => W x ^ 2 * f x
  moment1 : ∀ i, Integrable fun x => x i * f x
  moment2 : ∀ i j, Integrable fun x => x i * x j * f x

namespace Potential

variable {f : Density n} (P : Potential f)

def height (k : ℕ) (x : V n) : ℝ :=
  if 0 < f x then max 0 (1 - P.W x / k) else 0

def mass (k : ℕ) : ℝ := ∫ x, P.height k x ^ k

def horiz (k : ℕ) : Density n := fun x => P.height k x ^ k / P.mass k

def expect (k : ℕ) (g : Density n) : ℝ := ∫ x, g x * P.horiz k x

def mean2 (k : ℕ) : Mat n := Matrix.of fun i j => P.expect k (fun x => x i * x j)

def sigma (k : ℕ) : Mat n := Matrix.of fun i j =>
  P.mean2 k i j - P.expect k (fun x => x i) * P.expect k (fun x => x j)

theorem height_meas (k : ℕ) : Measurable (P.height k) := by
  have hm := P.meas
  exact Measurable.ite (measurableSet_lt measurable_const P.law.upper.measurable)
    (measurable_const.max (measurable_const.sub (hm.div_const _))) measurable_const

theorem height_nonneg (k : ℕ) (x : V n) : 0 ≤ P.height k x := by
  unfold height
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem height_bound {k : ℕ} (hk : 0 < k) (x : V n) : P.height k x ^ k ≤ P.M * f x := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold height
  split
  next hx =>
    rw [← P.rep x hx]
    have h : max 0 (1 - P.W x / k) ≤ Real.exp (-P.W x / k) := by
      refine max_le (Real.exp_pos _).le ?_
      simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-P.W x / k)
    refine (pow_le_pow_left₀ (le_max_left _ _) h k).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk'.ne']
  next =>
    rw [zero_pow hk.ne']
    exact mul_nonneg P.pos.le (P.law.nonneg x)

theorem height_limit (x : V n) :
    Tendsto (fun k : ℕ => P.height k x ^ k) atTop (𝓝 (P.M * f x)) := by
  rcases (P.law.nonneg x).eq_or_lt with hx|hx
  · rw [← hx, mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [height, ← hx, hk.ne']
  rw [← P.rep x hx]
  apply (Real.tendsto_one_add_div_pow_exp (-P.W x)).congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (P.W x)),
    eventually_gt_atTop 0] with k hk hk'
  have hk'' : 0 < (k : ℝ) := by exact_mod_cast hk'
  have hm : 0 ≤ 1 - P.W x / k := sub_nonneg.mpr ((div_le_iff₀ hk'').mpr (by simpa using hk.le))
  simp only [height, hx, ↓reduceIte, max_eq_right hm]
  rw [neg_div, sub_eq_add_neg]

theorem mass_limit : Tendsto P.mass atTop (𝓝 P.M) := by
  have he : (∫ x, P.M * f x) = P.M := by rw [integral_const_mul, P.law.mass, mul_one]
  unfold mass
  conv_rhs => rw [← he]
  · refine tendsto_integral_filter_of_dominated_convergence (fun x => P.M * f x)
      (.of_forall fun k => ((P.height_meas k).pow_const k).aestronglyMeasurable)
      ?_ (P.law.integrable.const_mul P.M) (.of_forall P.height_limit)
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (P.height_nonneg k x) k)]
      exact P.height_bound hk x

theorem horiz_limit (x : V n) : Tendsto (fun k => P.horiz k x) atTop (𝓝 (f x)) := by
  simpa [horiz, mul_div_cancel_left₀ _ P.pos.ne', Pi.div_def] using
    (P.height_limit x).div P.mass_limit P.pos.ne'

theorem horiz_bound : ∀ᶠ k in atTop, ∀ x, 0 ≤ P.horiz k x ∧ P.horiz k x ≤ 2 * f x := by
  filter_upwards [eventually_gt_atTop 0, P.mass_limit.eventually
    (lt_mem_nhds (half_lt_self P.pos))] with k hk hm x
  have hm' : 0 < P.mass k := (half_pos P.pos).trans hm
  unfold horiz
  refine ⟨div_nonneg (pow_nonneg (P.height_nonneg k x) k) hm'.le,
    (div_le_iff₀ hm').mpr ((P.height_bound hk x).trans ?_)⟩
  nlinarith [mul_le_mul_of_nonneg_right hm.le (P.law.nonneg x)]

theorem horiz_meas (k : ℕ) : Measurable (P.horiz k) :=
  ((P.height_meas k).pow_const k).div_const _

theorem expect_limit {g : Density n} (hg : Measurable g)
    (hi : Integrable fun x => g x * f x) :
    Tendsto (fun k => P.expect k g) atTop (𝓝 (∫ x, g x * f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * |g x * f x|)
    (.of_forall fun k => (hg.mul (P.horiz_meas k)).aestronglyMeasurable)
    ?_ (hi.abs.const_mul 2) (.of_forall fun x => (P.horiz_limit x).const_mul _)
  filter_upwards [P.horiz_bound] with k hk
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk x).1,
      abs_of_nonneg (P.law.nonneg x), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hk x).2 (abs_nonneg _)

theorem tv_limit : Tendsto (fun k => tv (P.horiz k) (cube n)) atTop (𝓝 (tv f (cube n))) := by
  have h := cube_isLaw n
  unfold tv
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * f x + cube n x)
    (.of_forall fun k => (((P.horiz_meas k).aestronglyMeasurable.sub
      h.integrable.aestronglyMeasurable).norm)) ?_
    ((P.law.integrable.const_mul 2).add h.integrable)
    (.of_forall fun x => ((P.horiz_limit x).sub_const _).abs)
  filter_upwards [P.horiz_bound] with k hk
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hk x).1, abs_of_nonneg (h.nonneg x)]
    exact add_le_add_left (hk x).2 _

theorem mean2_limit (hc : Centered f) (i j : Fin n) :
    Tendsto (fun k => P.mean2 k i j) atTop (𝓝 (cov f i j)) := by
  have he : cov f i j = ∫ x, x i * x j * f x := by
    simp [cov, show mean f = 0 from hc]
  rw [he]
  exact P.expect_limit (by fun_prop) (P.moment2 i j)

theorem sigma_limit (hc : Centered f) : Tendsto P.sigma atTop (𝓝 (cov f)) := by
  have hm (i : Fin n) :
      Tendsto (fun k => P.expect k (fun x => x i)) atTop (𝓝 0) := by
    have h := P.expect_limit (by fun_prop) (P.moment1 i)
    change Tendsto _ _ (𝓝 (mean f i)) at h
    rw [show mean f = 0 from hc] at h
    exact h
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (P.mean2_limit hc i j).sub ((hm i).mul (hm j))
  rw [zero_mul, sub_zero] at h
  exact h

theorem raw_limit (hc : Centered f) :
    Tendsto (fun k => frob ((3 : ℝ) • P.mean2 k - 1)) atTop (𝓝 (covError f)) := by
  apply Tendsto.sqrt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((P.mean2_limit hc i j).const_mul 3).sub_const ((1 : Mat n) i j)).pow 2

theorem entropy :
    -(∫ x, f x * Real.log (f x)) = Real.log P.M + ∫ x, P.W x * f x := by
  have he : (fun x => f x * Real.log (f x)) =
      fun x => -(Real.log P.M * f x + P.W x * f x) := by
    funext x
    rcases (P.law.nonneg x).eq_or_lt with hx|hx
    · simp [← hx]
    have ht := congrArg Real.log (P.rep x hx)
    rw [Real.log_exp, Real.log_mul P.pos.ne' hx.ne'] at ht
    linear_combination -f x * ht
  rw [he, integral_neg, neg_neg,
    integral_add (P.law.integrable.const_mul _) P.first, integral_const_mul, P.law.mass, mul_one]

def vertical (k : ℕ) : ℝ := P.expect k (fun x => P.height k x ^ 2)

theorem vertical_id : ∀ᶠ k : ℕ in atTop, P.vertical k =
    1 - (2 * P.expect k P.W - P.expect k (fun x => P.W x ^ 2) / k) / k := by
  filter_upwards [eventually_gt_atTop 0, P.horiz_bound, P.mass_limit.eventually
    (lt_mem_nhds P.pos)] with k hk hb hm
  have hz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hnorm : (∫ x, P.horiz k x) = 1 := by
    unfold horiz
    rw [integral_div]
    exact div_self hm.ne'
  have hint : Integrable (P.horiz k) := Integrable.of_integral_ne_zero (by simp [hnorm])
  have hai {g : Density n} (h : Measurable g) (hi : Integrable fun x => g x * f x) :
      Integrable (fun x => g x * P.horiz k x) := by
    apply (hi.abs.const_mul 2).mono' (h.mul (P.horiz_meas k)).aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hb x).1,
        abs_of_nonneg (P.law.nonneg x)]
      nlinarith [mul_le_mul_of_nonneg_left (hb x).2 (abs_nonneg (g x))]
  have h1 := hai P.meas P.first
  have h2 := hai (P.meas.pow_const 2) P.second
  unfold vertical expect
  have he (x : V n) : P.height k x ^ 2 * P.horiz k x =
      P.horiz k x - (2 * (P.W x * P.horiz k x) - P.W x ^ 2 * P.horiz k x / k) / k := by
    rcases (P.height_nonneg k x).eq_or_lt with hx|hx
    · have ho : P.horiz k x = 0 := by simp [horiz, ← hx, hk.ne']
      simp [ho]
    have hy : P.height k x = 1 - P.W x / k := by
      unfold height at hx ⊢
      split at hx <;> rename_i h
      · simp only [h, ↓reduceIte, max_eq_right (show 0 < 1 - P.W x / k by simpa using hx).le]
      · exact (lt_irrefl 0 hx).elim
    rw [hy]
    field_simp
    ring
  simp_rw [he]
  have hs : Integrable (fun x => (2 * (P.W x * P.horiz k x) - P.W x ^ 2 * P.horiz k x / k) / k) :=
    ((h1.const_mul 2).sub (h2.div_const (k : ℝ))).div_const (k : ℝ)
  rw [integral_sub hint hs,
    hnorm, integral_div, integral_sub (h1.const_mul 2) (h2.div_const _),
    integral_const_mul, integral_div]

theorem vertical_limit :
    Tendsto (fun k : ℕ => -(k : ℝ) * Real.log (P.vertical k)) atTop
      (𝓝 (2 * ∫ x, P.W x * f x)) :=
  vertical_log (P.expect_limit P.meas P.first)
    (P.expect_limit (P.meas.pow_const 2) P.second) P.vertical_id

def liftGap (k : ℕ) : ℝ := 2 * Real.log (P.mass k) - n * Real.log 12 -
    Real.log (P.sigma k).det + -(k : ℝ) * Real.log (P.vertical k)

theorem gap_limit (hc : Centered f) : Tendsto P.liftGap atTop (𝓝 (G f)) := by
  have hdet : Tendsto (fun k => (P.sigma k).det) atTop (𝓝 (cov f).det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp (P.sigma_limit hc)
  have hd := hdet.log P.law.cov_posDef.det_pos.ne'
  have hl := ((((P.mass_limit.log P.pos.ne').const_mul 2).sub_const
    (n * Real.log 12)).sub hd).add P.vertical_limit
  unfold G
  rw [P.entropy]
  convert hl using 2
  · rfl
  · ring

/-- A midpoint majorant for the second potential moment. -/
theorem potential_second (hf : IsLaw f) {z : V n} (hz : 0 < f z) (hb : ∀ x, f x ≤ f z) :
    Integrable (fun x => (Real.log (f z) - Real.log (f x)) ^ 2 * f x) := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr' : r + r = 1 := by norm_num [r]
  have hi : Integrable (fun x => f (r • x + r • z)) :=
    ((measurePreserving_add_right volume (r • z)).integrable_comp_of_integrable
      hf.integrable).comp_smul hr.ne'
  have hm := hf.upper.measurable
  apply (hi.const_mul 16).mono'
    (((measurable_const.sub hm.log).pow_const 2).mul hm).aestronglyMeasurable
  refine .of_forall fun x => ?_
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg _))]
  rcases (hf.nonneg x).eq_or_lt with hx|hx
  · rw [← hx, mul_zero]
    exact mul_nonneg (by norm_num) (hf.nonneg _)
  have hx' : x ∈ {y | 0 < f y} := hx
  have hz' : z ∈ {y | 0 < f y} := hz
  have hmpos : 0 < f (r • x + r • z) := hf.concave.1 hx' hz' hr.le hr.le hr'
  have hmle := hf.concave.2 hx' hz' hr.le hr.le hr'
  simp only [smul_eq_mul, r] at hmle
  let w := Real.log (f z) - Real.log (f x)
  have hw : 0 ≤ w := sub_nonneg.mpr (Real.log_le_log hx (hb x))
  have hq : w / 4 ≤ Real.exp (w / 4) := by linarith [Real.add_one_le_exp (w / 4)]
  have hsq : w ^ 2 ≤ 16 * Real.exp (w / 2) := by
    have h := pow_le_pow_left₀ (by positivity) hq 2
    rw [sq (Real.exp _), ← Real.exp_add, show w / 4 + w / 4 = w / 2 by ring] at h
    nlinarith
  have he : Real.exp (w/2) * f x ≤ f (r • x + r • z) := by
    rw [← Real.log_le_log_iff (by positivity) hmpos, Real.log_mul (Real.exp_pos _).ne' hx.ne',
      Real.log_exp]
    unfold w
    linarith
  exact (mul_le_mul_of_nonneg_right hsq hx.le).trans (by linarith)

open LogConcaveEntropy278.Affine in
theorem exists_potential (hf : IsLaw f) : Nonempty (Potential f) := by
  obtain ⟨z, hz, hb⟩ := hf.asLogLaw.mode
  refine ⟨⟨fun x => Real.log (f z) - Real.log (f x), (f z)⁻¹, inv_pos.mpr hz, hf,
    measurable_const.sub hf.upper.measurable.log, fun x hx =>
      sub_nonneg.mpr (Real.log_le_log hx (hb x)), ⟨z, hz, sub_self _⟩, ?_, ?_,
      potential_second hf hz hb, integrable_coord hf.asLogLaw.law hf.finiteMoments,
      integrable_coord_mul hf.asLogLaw.law hf.finiteMoments⟩⟩
  · intro x hx
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hz, inv_mul_eq_div]
  · have he : (fun x => (Real.log (f z) - Real.log (f x)) * f x) =
        (fun x => Real.log (f z) * f x) - (fun x => f x * Real.log (f x)) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [he]
    exact (hf.integrable.const_mul _).sub hf.finiteEntropy

end Potential

end Match
end Diagonal

