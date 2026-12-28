-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

/-! §6. All section densities are taken with respect to Lebesgue measure.
The relative one-coordinate density on the interval is twice `marginal`. -/

variable {n : ℕ}

def zi (B : ℝ) (f : Density n) (i : Fin n) : ℝ :=
  1 - 3 * cov f i i + (B - 3) * mean f i ^ 2

def z (B : ℝ) (f : Density n) : ℝ := ∑ i, zi B f i

theorem z_eq (B : ℝ) (f : Density n) :
    z B f = Z f + (B - 3) * ∑ i, mean f i ^ 2 := by
  simp [z, zi, Z, Matrix.trace, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

theorem cubeVolume (n : ℕ) : volume.real (Q n) = 2 ^ n := by
  have h : Q n = univ.pi (fun _ : Fin n => Icc (-1 : ℝ) 1) := by
    ext x
    simp [Q, abs_le, Pi.le_def, forall_and]
  rw [Measure.real, h, volume_pi_pi]
  norm_num [Real.volume_Icc, ENNReal.toReal_pow, ENNReal.toReal_ofReal]

theorem cube_mass (n : ℕ) : (∫ x, cube n x) = 1 := by
  have h : MeasurableSet (Q n) := by
    simp only [Q, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  unfold cube uniform
  rw [integral_indicator h, setIntegral_const, smul_eq_mul, cubeVolume,
    mul_inv_cancel₀ (by positivity)]

theorem cube_integrable (n : ℕ) : Integrable (cube n) :=
  Integrable.of_integral_ne_zero (by rw [cube_mass]; exact one_ne_zero)

theorem cube_nonneg (x : V n) : 0 ≤ cube n x := by
  simp only [cube, uniform, indicator]
  split <;> positivity

def line : ℝ → ℝ := fun t => if |t| ≤ 1 then (1 / 2 : ℝ) else 0

theorem cube_split (i : Fin (n+1)) (t : ℝ) (y : V n) :
    cube (n+1) (i.insertNth t y) = line t * cube n y := by
  have h : i.insertNth t y ∈ Q (n+1) ↔ |t| ≤ 1 ∧ y ∈ Q n := by
    simp [Q, i.forall_iff_succAbove]
  simp only [cube, uniform, indicator, h, cubeVolume, line]
  split_ifs <;> first | tauto | ring

def sectionAt (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) (y : V n) : ℝ :=
  f (i.insertNth t y)

def marginal (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) : ℝ :=
  ∫ y, sectionAt f i t y

def cond (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) : Density n :=
  if marginal f i t = 0 then cube n else fun y => sectionAt f i t y / marginal f i t

theorem split_integrable_iff (F : Density (n+1)) (i : Fin (n+1)) :
    Integrable (fun p : ℝ × V n => sectionAt F i p.1 p.2)
      ((volume : Measure ℝ).prod volume) ↔ Integrable F :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (g := F)

theorem integrate_split {F : Density (n+1)} (hF : Integrable F) (i : Fin (n+1)) :
    (∫ x, F x) = ∫ t, ∫ y, sectionAt F i t y := by
  rw [← (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.integral_comp' F]
  exact integral_prod _ ((split_integrable_iff F i).mpr hF)

theorem marginal_integrable {f : Density (n+1)} (hf : IsLaw f) (i : Fin (n+1)) :
    Integrable (marginal f i) :=
  ((split_integrable_iff f i).mpr hf.integrable).integral_prod_left

theorem marginal_nonneg {f : Density (n+1)} (hf : IsLaw f) (i : Fin (n+1)) (t : ℝ) :
    0 ≤ marginal f i t :=
  integral_nonneg fun _ => hf.nonneg _

theorem marginal_mass {f : Density (n+1)} (hf : IsLaw f) (i : Fin (n+1)) :
    (∫ t, marginal f i t) = 1 :=
  (integrate_split hf.integrable i).symm.trans hf.mass

theorem line_mass : (∫ t, line t) = 1 := by
  have h := integrate_split (cube_integrable 1) (0 : Fin 1)
  simp only [sectionAt, cube_split, integral_const_mul, cube_mass, mul_one] at h
  exact h.symm

theorem line_integrable : Integrable line :=
  Integrable.of_integral_ne_zero (by rw [line_mass]; exact one_ne_zero)

theorem sqdiff_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ a + b := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

theorem sqdiff_integrable {α : Type*} [MeasureSpace α] {f g : α → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    Integrable (fun x => (Real.sqrt (f x) - Real.sqrt (g x))^2) := by
  refine (hf.add hg).mono' ?_ (Eventually.of_forall fun x => ?_)
  · have := hf.aestronglyMeasurable
    have := hg.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sqdiff_le _ _ (hf0 x) (hg0 x)

theorem J_le_two {f : Density n} (hf : IsLaw f) : J f ≤ 2 := by
  refine le_trans (integral_mono (sqdiff_integrable hf.integrable (cube_integrable n)
    hf.nonneg cube_nonneg) (hf.integrable.add (cube_integrable n))
    (fun x => sqdiff_le _ _ (hf.nonneg x) (cube_nonneg x))) ?_
  simp only [Pi.add_apply]
  rw [integral_add hf.integrable (cube_integrable n), hf.mass, cube_mass]
  norm_num


def shift (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) : ℝ :=
  2 * marginal f i t - 1

def vMarg (f : Density (n+1)) (i : Fin (n+1)) : ℝ :=
  ∫ t, line t * (shift f i t)^2

def proj (f : Density (n+1)) (i : Fin (n+1)) (x : V (n+1)) : ℝ :=
  cube (n+1) x * (2 * marginal f i (x i))

def cost (f : Density (n+1)) (i : Fin (n+1)) (x : V (n+1)) : ℝ :=
  (Real.sqrt (f x) - Real.sqrt (proj f i x))^2

theorem marginal_line {f : Density (n+1)} (hc : OnCube f) (i : Fin (n+1)) (t : ℝ) :
    line t * (2 * marginal f i t) = marginal f i t := by
  by_cases ht : |t| ≤ 1
  · simp only [line, ite_eq_left ht]
    ring
  · have hz : ∀ y : V n, sectionAt f i t y = 0 := by
      intro y
      apply hc
      intro h
      exact ht (by simpa using h i)
    simp [marginal, hz]

theorem proj_split {f : Density (n+1)} (hc : OnCube f) (i : Fin (n+1)) (t : ℝ) (y : V n) :
    sectionAt (proj f i) i t y = marginal f i t * cube n y := by
  simp only [sectionAt, proj, cube_split, Fin.insertNth_apply_same]
  rw [mul_right_comm, marginal_line hc]

theorem cost_integrable {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f) (i : Fin (n+1)) :
    Integrable (cost f i) := by
  have hi : Integrable (proj f i) := by
    rw [← split_integrable_iff _ i]
    simp only [proj_split hc]
    exact (marginal_integrable hf i).mul_prod (cube_integrable n)
  exact sqdiff_integrable hf.integrable hi hf.nonneg fun x =>
    mul_nonneg (cube_nonneg x) (mul_nonneg (by norm_num) (marginal_nonneg hf _ _))

/-- The conditional Hellinger loss equals the joint loss against the
product of the actual marginal and the lower-dimensional cube. -/
theorem cost_slice {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f) (i : Fin (n+1)) :
    ∀ᵐ t, (∫ y, sectionAt (cost f i) i t y) = marginal f i t * J (cond f i t) := by
  filter_upwards [((split_integrable_iff f i).mpr hf.integrable).prod_right_ae] with t ht
  by_cases h : marginal f i t = 0
  · have he : sectionAt f i t =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => hf.nonneg _) ht).mp h
    rw [h, zero_mul]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he] with y hy
    change (Real.sqrt (sectionAt f i t y) - Real.sqrt (sectionAt (proj f i) i t y))^2 = 0
    simp [hy, proj_split hc, h]
  · rw [J, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (Real.sqrt (sectionAt f i t y) - Real.sqrt (sectionAt (proj f i) i t y))^2 = _
    rw [proj_split hc, cond, ite_eq_right h]
    have hp := marginal_nonneg hf i t
    have he : sectionAt f i t y = marginal f i t * (sectionAt f i t y / marginal f i t) :=
      (mul_div_cancel₀ _ h).symm
    conv_lhs => lhs; lhs; arg 1; rw [he]
    rw [Real.sqrt_mul hp, Real.sqrt_mul hp, ← mul_sub, mul_pow, Real.sq_sqrt hp]

theorem cost_expectation {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (i : Fin (n+1)) :
    Integrable (fun t => marginal f i t * J (cond f i t)) ∧
    (∫ x, cost f i x) = ∫ t, marginal f i t * J (cond f i t) := by
  have hi := cost_integrable hf hc i
  exact ⟨((split_integrable_iff _ i).mpr hi).integral_prod_left.congr (cost_slice hf hc i),
    (integrate_split hi i).trans (integral_congr_ae (cost_slice hf hc i))⟩

theorem centered_shift {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f) (i : Fin (n+1)) :
    Integrable (fun t => line t * shift f i t) ∧ (∫ t, line t * shift f i t) = 0 := by
  have he : ∀ t, line t * shift f i t = marginal f i t - line t := by
    intro t
    rw [shift, mul_sub, marginal_line hc, mul_one]
  simp only [he, integral_sub (marginal_integrable hf i) line_integrable, marginal_mass hf,
    line_mass, sub_self, and_true]
  exact (marginal_integrable hf i).sub line_integrable

theorem lift_line {a : ℝ → ℝ} (i : Fin (n+1)) (ha : Integrable (fun t => line t * a t)) :
    Integrable (fun x => cube (n+1) x * a (x i)) ∧
    (∫ x, cube (n+1) x * a (x i)) = ∫ t, line t * a t := by
  have he : ∀ t y, sectionAt (fun x => cube (n+1) x * a (x i)) i t y =
      line t * a t * cube n y := by
    intro t y
    simp only [sectionAt, cube_split, Fin.insertNth_apply_same, mul_right_comm]
  have hi : Integrable (fun x => cube (n+1) x * a (x i)) := by
    rw [← split_integrable_iff _ i]
    simp only [he]
    exact ha.mul_prod (cube_integrable n)
  refine ⟨hi, ?_⟩
  rw [integrate_split hi i]
  simp only [he, integral_const_mul, cube_mass, mul_one]

theorem shift_orthogonal {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (i j : Fin (n+1)) (hij : j ≠ i) :
    Integrable (fun x => cube (n+1) x * shift f i (x i) * shift f j (x j)) ∧
    (∫ x, cube (n+1) x * shift f i (x i) * shift f j (x j)) = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have h := centered_shift hf hc i
  have hj := (centered_shift hf hc (i.succAbove k)).1
  let F := fun x => cube (n+1) x * shift f i (x i) * shift f (i.succAbove k) (x (i.succAbove k))
  have he : ∀ t y, sectionAt F i t y =
      (line t * shift f i t) * (cube n y * shift f (i.succAbove k) (y k)) := by
    intro t y
    simp only [F, sectionAt, cube_split, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  have hi : Integrable F := by
    rw [← split_integrable_iff _ i]
    simp only [he]
    refine h.1.mul_prod (g := fun y : V n => cube n y * shift f (i.succAbove k) (y k)) ?_
    cases n with
    | zero => exact Fin.elim0 k
    | succ n => exact (lift_line k hj).1
  refine ⟨hi, (integrate_split hi i).trans ?_⟩
  simp only [he, integral_const_mul, integral_mul_const, h.2, zero_mul]


def Flat (f : Density (n+1)) (s : ℝ) : Prop :=
  ∀ i, ∀ᵐ t, |t| ≤ 1 → |shift f i t| ≤ s

theorem shift_square {f : Density (n+1)} {s : ℝ} (hf : IsLaw f) (hs : Flat f s)
    (i : Fin (n+1)) : Integrable (fun t => line t * (shift f i t)^2) := by
  refine (line_integrable.mul_const (s^2)).mono' ?_ ?_
  · have hm := (marginal_integrable hf i).aestronglyMeasurable
    have hl := line_integrable.aestronglyMeasurable
    unfold shift
    fun_prop
  filter_upwards [hs i] with t ht
  by_cases h : |t| ≤ 1
  · have h2 := pow_le_pow_left₀ (abs_nonneg _) (ht h) 2
    rw [sq_abs] at h2
    simp only [line, ite_eq_left h, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / 2 *
      (shift f i t)^2)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · simp [line, h]

def sumShift (f : Density (n+1)) (x : V (n+1)) : ℝ := ∑ i, shift f i (x i)

theorem variance_sum {f : Density (n+1)} {s : ℝ} (hf : IsLaw f) (hc : OnCube f) (hs : Flat f s) :
    Integrable (fun x => cube (n+1) x * sumShift f x ^ 2) ∧
    (∫ x, cube (n+1) x * sumShift f x ^ 2) = ∑ i, vMarg f i := by
  let F := fun i j (x : V (n+1)) => cube (n+1) x * shift f i (x i) * shift f j (x j)
  have hi : ∀ i j, Integrable (F i j) := by
    intro i j
    by_cases h : j = i
    · subst j
      simpa only [F, mul_assoc, ← sq] using
        (lift_line (a := fun t => (shift f i t)^2) i (shift_square hf hs i)).1
    exact (shift_orthogonal hf hc i j h).1
  have hsum : ∀ i, Integrable (fun x => ∑ j, F i j x) :=
    fun i => integrable_finsetSum _ fun j _ => hi i j
  have he : ∀ x, cube (n+1) x * sumShift f x ^ 2 = ∑ i, ∑ j, F i j x := by
    intro x
    simp only [sumShift, sq, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, F]
    exact Finset.sum_comm
  simp only [he]
  refine ⟨integrable_finsetSum _ fun i _ => hsum i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
  · simpa only [F, mul_assoc, ← sq, vMarg] using
      (lift_line (a := fun t => (shift f i t)^2) i (shift_square hf hs i)).2
  · exact fun j _ h => (shift_orthogonal hf hc i j h).2
  · simp

/-- AM-GM on the marginal square root makes the variance term precisely
the second quantity in Lemma 5.2. -/
theorem point_cost (a b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (Real.sqrt a - Real.sqrt b)^2 ≤
      (Real.sqrt a - Real.sqrt (b * r))^2 +
      (Real.sqrt a - Real.sqrt b) * Real.sqrt b * (r - 1) := by
  rw [Real.sqrt_mul hb]
  have h := mul_nonneg (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
    (sq_nonneg (Real.sqrt r - 1))
  rw [sub_sq, Real.sq_sqrt hr] at h
  rw [sub_sq, sub_sq, mul_pow, Real.sq_sqrt hr]
  linarith only [h]

theorem total_cost {f : Density (n+1)} (hf : IsLaw f) (x : V (n+1)) :
    ((n+1 : ℕ) - 1/4 : ℝ) * (Real.sqrt (f x) - Real.sqrt (cube (n+1) x))^2 ≤
      (∑ i, cost f i x) + cube (n+1) x * sumShift f x ^ 2 := by
  let a := Real.sqrt (f x)
  let b := Real.sqrt (cube (n+1) x)
  have h : ∀ i, (a-b)^2 ≤ cost f i x + (a-b) * b * shift f i (x i) :=
    fun i => point_cost _ _ _ (cube_nonneg x)
      (mul_nonneg (by norm_num) (marginal_nonneg hf i (x i)))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  have hs := sq_nonneg ((a-b)/2 - b * sumShift f x)
  rw [sub_sq, mul_pow, show b^2 = _ from Real.sq_sqrt (cube_nonneg x)] at hs
  change ((n+1 : ℕ) - 1/4 : ℝ) * (a-b)^2 ≤ _
  unfold sumShift at hs ⊢
  linarith only [hs, ht]

/-- Young's inequality with a fixed quarter of slack, before applying induction. -/
theorem affinity_estimate {f : Density (n+1)} {s : ℝ}
    (hf : IsLaw f) (hc : OnCube f) (hs : Flat f s) :
    ((n+1 : ℕ) - 1/4 : ℝ) * J f ≤
      (∑ i, ∫ t, marginal f i t * J (cond f i t)) + ∑ i, vMarg f i := by
  have hv := variance_sum hf hc hs
  have hi : Integrable (fun x => ∑ i, cost f i x) :=
    integrable_finsetSum _ fun i _ => cost_integrable hf hc i
  have hj := sqdiff_integrable hf.integrable (cube_integrable (n+1)) hf.nonneg cube_nonneg
  have h := integral_mono (hj.const_mul ((n+1 : ℕ) - 1/4 : ℝ))
    (hi.add hv.1) (fun x => total_cost hf x)
  simp only [Pi.add_apply, integral_const_mul, integral_add hi hv.1, hv.2,
    integral_finsetSum _ (fun i _ => cost_integrable hf hc i),
    fun i => (cost_expectation hf hc i).2] at h
  exact h


theorem cond_law {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f) (i : Fin (n+1))
    (t : ℝ) (hp : 0 < marginal f i t) : IsLaw (cond f i t) ∧ OnCube (cond f i t) := by
  let T : V n → V (n+1) := fun y => i.insertNth t y
  have hT : Continuous T := by
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [T, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨continuous_const, fun j => continuous_apply j⟩
  have haff : ∀ (y w : V n) (a b : ℝ), a + b = 1 →
      T (a • y + b • w) = a • T y + b • T w := by
    intro y w a b h
    ext j
    revert j
    rw [i.forall_iff_succAbove]
    simp only [T, Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, smul_eq_mul]
    simp [← add_mul, h]
  have pos : ∀ y, 0 < sectionAt f i t y / marginal f i t ↔ 0 < f (T y) := by
    intro y
    rw [lt_div_iff₀ hp, zero_mul]
    rfl
  have hcvg : Convex ℝ {y | 0 < sectionAt f i t y / marginal f i t} := by
    intro y hy w hw a b ha hb h
    apply (pos _).mpr
    rw [haff y w a b h]
    exact hf.concave.1 ((pos _).mp hy) ((pos _).mp hw) ha hb h
  rw [cond, ite_eq_right hp.ne']
  refine ⟨⟨fun y => div_nonneg (hf.nonneg _) hp.le, ?_, ?_, hcvg, ?_⟩, ?_⟩
  · rw [integral_div]
    exact div_self hp.ne'
  · intro x b hb
    have h := hf.upper (T x) (b * marginal f i t) ((div_lt_iff₀ hp).mp hb)
    exact (hT.continuousAt.eventually h).mono fun _ hy => (div_lt_iff₀ hp).mpr hy
  · intro y hy w hw a b ha hb h
    have h1 := (pos y).mp hy
    have h2 := (pos w).mp hw
    have h3 := (pos _).mp (hcvg hy hw ha hb h)
    change a • Real.log (f (T y) / _) + b • Real.log (f (T w) / _) ≤
      Real.log (f (T (a • y + b • w)) / _)
    rw [Real.log_div h1.ne' hp.ne', Real.log_div h2.ne' hp.ne',
      Real.log_div h3.ne' hp.ne', haff _ _ _ _ h]
    have hl := hf.concave.2 h1 h2 ha hb h
    simp only [smul_eq_mul] at hl ⊢
    linarith only [hl, congrArg (fun u => u * Real.log (marginal f i t)) h]
  · intro y hy
    have h : T y ∉ Q (n+1) := by
      intro hh
      apply hy
      exact fun j => by simpa [T] using hh (i.succAbove j)
    exact div_eq_zero_iff.mpr (Or.inl (hc _ h))

def second (f : Density n) (j : Fin n) : ℝ := ∫ x, x j ^ 2 * f x

theorem moment_int {f : Density n} (hf : IsLaw f) (hc : OnCube f) (j : Fin n) (k : ℕ) :
    Integrable (fun x => x j ^ k * f x) := by
  refine hf.integrable.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((continuous_apply j).pow k).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable
  by_cases hx : x ∈ Q n
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf.nonneg x)]
    exact mul_le_of_le_one_left (hf.nonneg _) (pow_le_one₀ (abs_nonneg _) (hx j))
  simp [hc x hx]

theorem zi_eq {f : Density n} (hf : IsLaw f) (hc : OnCube f) (B : ℝ) (i : Fin n) :
    zi B f i = 1 - 3 * second f i + B * mean f i ^ 2 := by
  have hm : Integrable (fun x => x i * f x) := by simpa using moment_int hf hc i 1
  have he : ∀ x, (x i - mean f i) * (x i - mean f i) * f x =
      x i ^ 2 * f x - (2 * mean f i) * (x i * f x) + mean f i ^ 2 * f x :=
    fun x => by ring
  simp only [zi, cov, Matrix.of_apply, Pi.sub_apply, he]
  have hs : Integrable (fun x => x i ^ 2 * f x - (2 * mean f i) * (x i * f x)) :=
    (moment_int hf hc i 2).sub (hm.const_mul _)
  rw [integral_add hs (hf.integrable.const_mul _), integral_sub (moment_int hf hc i 2) (hm.const_mul _),
    integral_const_mul, integral_const_mul, hf.mass]
  unfold second mean
  ring


theorem mean_abs {f : Density n} (hf : IsLaw f) (hc : OnCube f) (j : Fin n) :
    |mean f j| ≤ 1 := by
  have hi : Integrable (fun x => x j * f x) := by simpa using moment_int hf hc j 1
  unfold mean
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) (le_trans
    (integral_mono hi.norm hf.integrable ?_) hf.mass.le)
  intro x
  change ‖x j * f x‖ ≤ f x
  by_cases hx : x ∈ Q n
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_left (hf.nonneg _) (hx j)
  simp [hc _ hx]

theorem moment_cond {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (i : Fin (n+1)) (j : Fin n) (k : ℕ) :
    Integrable (fun t => marginal f i t * ∫ y, y j ^ k * cond f i t y) ∧
    (∫ t, marginal f i t * ∫ y, y j ^ k * cond f i t y) =
      ∫ x, x (i.succAbove j) ^ k * f x := by
  let F := fun x => x (i.succAbove j) ^ k * f x
  have hi : Integrable F := moment_int hf hc (i.succAbove j) k
  have he : (fun t => ∫ y, sectionAt F i t y) =ᵐ[volume]
      (fun t => marginal f i t * ∫ y, y j ^ k * cond f i t y) := by
    filter_upwards [((split_integrable_iff f i).mpr hf.integrable).prod_right_ae] with t ht
    rw [← integral_const_mul]
    by_cases h : marginal f i t = 0
    · have hz : sectionAt f i t =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => hf.nonneg _) ht).mp h
      refine integral_congr_ae ?_
      filter_upwards [hz] with y hy
      change f (i.insertNth t y) = 0 at hy
      simp [sectionAt, F, h, hy]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sectionAt, F, Fin.insertNth_apply_succAbove, cond, ite_eq_right h]
    rw [mul_left_comm (marginal _ _ _), mul_div_cancel₀ _ h]
  exact ⟨((split_integrable_iff F i).mpr hi).integral_prod_left.congr he,
    (integral_congr_ae he.symm).trans (integrate_split hi i).symm⟩

def drift (f : Density (n+1)) (i : Fin (n+1)) (j : Fin n) (t : ℝ) : ℝ :=
  marginal f i t * (mean (cond f i t) j - mean f (i.succAbove j)) ^ 2

theorem cond_mean_sq_int {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (i : Fin (n+1)) (j : Fin n) :
    Integrable (fun t => marginal f i t * mean (cond f i t) j ^ 2) := by
  have hi : Integrable (fun t => marginal f i t * mean (cond f i t) j) := by
    simpa [mean] using (moment_cond hf hc i j 1).1
  have hp := marginal_integrable hf i
  refine hp.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have he : (fun t => marginal f i t * mean (cond f i t) j ^ 2) =
        fun t => (marginal f i t * mean (cond f i t) j)^2 / marginal f i t := by
      ext t
      by_cases h : marginal f i t = 0
      · simp [h]
      field_simp
    rw [he]
    exact ((hi.aemeasurable.pow_const 2).div hp.aemeasurable).aestronglyMeasurable
  · rcases (marginal_nonneg hf i t).eq_or_lt with ht | ht
    · simp [← ht]
    have h := cond_law hf hc i t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht, abs_pow]
    exact mul_le_of_le_one_right ht.le (pow_le_one₀ (abs_nonneg _) (mean_abs h.1 h.2 j))

theorem drift_int {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (i : Fin (n+1)) (j : Fin n) : Integrable (drift f i j) := by
  have hi : Integrable (fun t => marginal f i t * mean (cond f i t) j) := by
    simpa [mean] using (moment_cond hf hc i j 1).1
  have h := ((cond_mean_sq_int hf hc i j).sub
    (hi.mul_const (2 * mean f (i.succAbove j)))).add
      ((marginal_integrable hf i).mul_const (mean f (i.succAbove j)^2))
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, drift]
  ring


/-- Keep absolute integrability with each evaluation of a scalar integral. -/
def Eval (F : ℝ → ℝ) (v : ℝ) : Prop := Integrable F ∧ (∫ t, F t) = v

theorem Eval.add {F G : ℝ → ℝ} {a b : ℝ} (h : Eval F a) (k : Eval G b) :
    Eval (fun t => F t + G t) (a + b) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩

theorem Eval.mul {F : ℝ → ℝ} {a : ℝ} (h : Eval F a) (b : ℝ) :
    Eval (fun t => b * F t) (b * a) :=
  ⟨h.1.const_mul b, by rw [integral_const_mul, h.2]⟩

theorem eval_sum {F : Fin n → ℝ → ℝ} {v : Fin n → ℝ} (h : ∀ j, Eval (F j) (v j)) :
    Eval (fun t => ∑ j, F j t) (∑ j, v j) := by
  refine ⟨integrable_finsetSum _ fun j _ => (h j).1, ?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1)]
  exact Finset.sum_congr rfl fun j _ => (h j).2

theorem zi_cond {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (B : ℝ) (i : Fin (n+1)) (j : Fin n) :
    Eval (fun t => marginal f i t * zi B (cond f i t) j)
      (zi B f (i.succAbove j) + B * ∫ t, drift f i j t) := by
  let m := mean f (i.succAbove j)
  have h0 : Eval (marginal f i) 1 := ⟨marginal_integrable hf i, marginal_mass hf i⟩
  have h1 : Eval (fun t => marginal f i t * mean (cond f i t) j) m := by
    simpa [Eval, m, mean] using moment_cond hf hc i j 1
  have h2 : Eval (fun t => marginal f i t * second (cond f i t) j)
      (second f (i.succAbove j)) := moment_cond hf hc i j 2
  have hd : Eval (drift f i j) _ := ⟨drift_int hf hc i j, rfl⟩
  have hh := (((h0.mul (1-B*m^2)).add (h2.mul (-3))).add
    (h1.mul (2*B*m))).add (hd.mul B)
  convert hh using 1
  · ext t
    rcases (marginal_nonneg hf i t).eq_or_lt with h | h
    · simp [drift, ← h]
    have hc' := cond_law hf hc i t h
    rw [zi_eq hc'.1 hc'.2]
    unfold drift m
    ring
  · rw [zi_eq hf hc]
    unfold m
    ring

def meanDrift (f : Density (n+1)) (i : Fin (n+1)) : ℝ := ∑ j, ∫ t, drift f i j t

theorem z_cond {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (B : ℝ) (i : Fin (n+1)) :
    Eval (fun t => marginal f i t * z B (cond f i t))
      (z B f - zi B f i + B * meanDrift f i) := by
  have h := eval_sum (zi_cond hf hc B i)
  unfold z meanDrift
  rw [Fin.sum_univ_succAbove (zi B f) i]
  simp only [Finset.mul_sum, Finset.sum_add_distrib] at h ⊢
  simpa only [add_sub_cancel_left] using h


/-- The proposition used at the preceding dimension. -/
def Bound (B ρ c : ℝ) (m : ℕ) : Prop :=
  ∀ f : Density m, IsLaw f → OnCube f → Pair f ρ → c * J f ≤ z B f

def SlicePairs (ρ : ℝ) (f : Density (n+1)) : Prop :=
  ∀ i, ∀ᵐ t, 0 < marginal f i t → Pair (cond f i t) ρ

theorem apply_ih {f : Density (n+1)} {B ρ c : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (ih : Bound B ρ c n) (hp : SlicePairs ρ f) :
    c * (∑ i, ∫ t, marginal f i t * J (cond f i t)) ≤
      (n : ℝ) * z B f + B * ∑ i, meanDrift f i := by
  have h : ∀ i, c * (∫ t, marginal f i t * J (cond f i t)) ≤
      z B f - zi B f i + B * meanDrift f i := by
    intro i
    have hz := z_cond hf hc B i
    rw [← integral_const_mul, ← hz.2]
    apply integral_mono_ae ((cost_expectation hf hc i).1.const_mul c) hz.1
    filter_upwards [hp i] with t ht
    rcases (marginal_nonneg hf i t).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 := cond_law hf hc i t h0
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _ h1.1 h1.2 (ht h0)) h0.le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_add, Nat.cast_one] at hs
  unfold z at *
  linarith only [hs]

/-- Conditioning spends half a coordinate on the summed shift of means.
The quarter left by the affinity estimate absorbs the marginal variance. -/
theorem flat_step {f : Density (n+1)} {B ρ c C s : ℝ}
    (hf : IsLaw f) (hc : OnCube f) (ih : Bound B ρ c n)
    (hp : SlicePairs ρ f) (hs : Flat f s) (hz : 0 ≤ z B f)
    (hd : B * ∑ i, meanDrift f i ≤ z B f / 2)
    (hv : ∑ i, vMarg f i ≤ C * z B f)
    (hc0 : 0 < c) (hcC : c * C ≤ 1/4) : c * J f ≤ z B f := by
  have h1 := mul_le_mul_of_nonneg_left (affinity_estimate hf hc hs) hc0.le
  have h2 := apply_ih hf hc ih hp
  have h3 := mul_le_mul_of_nonneg_left hv hc0.le
  have h4 := mul_le_mul_of_nonneg_right hcC hz
  push_cast at h1
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 3/4 by positivity)
  linarith only [h1, h2, h3, h4, hd]

theorem zero_bound (B ρ c : ℝ) : Bound B ρ c 0 := by
  intro f hf _ _
  have he : f = cube 0 := by
    ext x
    have h : (volume : Measure (V 0)) = Measure.dirac x :=
      Measure.volume_pi_eq_dirac x
    have h1 := hf.mass
    have h2 := cube_mass 0
    rw [h, integral_dirac] at h1 h2
    exact h1.trans h2.symm
  simp [he, J, z]

end Affinity
end Diagonal

