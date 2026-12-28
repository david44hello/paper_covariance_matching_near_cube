-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityCondition
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

/-- A coordinate box in Q, parametrized by its center and the fractions
removed in each coordinate. -/
structure Box (n : ℕ) where
  l : V n
  center : V n
  le : ∀ i, |center i| ≤ l i
  lt : ∀ i, l i < 1

theorem Q_closed (n : ℕ) : IsClosed (Q n) := by
  simp only [Q, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem Q_convex (n : ℕ) : Convex ℝ (Q n) := by
  have h : Q n = Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
    ext x
    simp [Q, abs_le, Pi.le_def, forall_and]
  rw [h]
  exact convex_Icc _ _

namespace Box

variable (P : Box n)

def loss : ℝ := ∑ i, P.l i
def vol : ℝ := ∏ i, (1 - P.l i)
def T (y : V n) : V n := fun i => P.center i + (1 - P.l i) * y i
def region : Set (V n) := P.T '' Q n
def mass (f : Density n) := ∫ x in P.region, f x
def inner (f : Density n) : Density n :=
  (Q n).indicator (fun y => (P.vol / P.mass f) * f (P.T y))

theorem l_nonneg (i : Fin n) : 0 ≤ P.l i := (abs_nonneg _).trans (P.le i)
theorem l_le (i : Fin n) : P.l i ≤ P.loss :=
  Finset.single_le_sum (f := P.l) (fun j _ => P.l_nonneg j) (Finset.mem_univ i)
theorem loss_nonneg : 0 ≤ P.loss := Finset.sum_nonneg fun i _ => P.l_nonneg i
theorem vol_pos : 0 < P.vol := Finset.prod_pos fun i _ => sub_pos.mpr (P.lt i)

theorem vol_lower : 1 - P.loss ≤ P.vol := by
  suffices ∀ s : Finset (Fin n), 1 - ∑ i ∈ s, P.l i ≤ ∏ i ∈ s, (1 - P.l i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (P.lt i).le))
    linarith only [mul_nonneg (P.l_nonneg i)
      (Finset.sum_nonneg (s := s) (fun j _ => P.l_nonneg j))]

theorem maps {y : V n} (hy : y ∈ Q n) : P.T y ∈ Q n := by
  intro i
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (sub_pos.mpr (P.lt i))]
  linarith only [P.le i, mul_le_of_le_one_right (sub_pos.mpr (P.lt i)).le (hy i)]

theorem continuous_T : Continuous P.T := by unfold T; fun_prop

theorem affine (x y : V n) (a b : ℝ) (h : a + b = 1) :
    P.T (a • x + b • y) = a • P.T x + b • P.T y := by
  ext i
  simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [congrArg (fun u => u * P.center i) h]

theorem inj : Function.Injective P.T := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (sub_pos.mpr (P.lt i)).ne' (add_left_cancel (congrFun h i))

theorem region_meas : MeasurableSet P.region :=
  (P.continuous_T.measurable.measurableEmbedding P.inj).measurableSet_image'
    (Q_closed n).measurableSet

theorem integral (F : Density n) :
    (∫ x in P.region, F x) = ∫ y in Q n, P.vol * F (P.T y) := by
  let M := Matrix.diagonal (fun i => 1 - P.l i)
  let L := M.mulVecLin.toContinuousLinearMap
  have he : P.T = fun y => P.center + L y := by
    ext y i
    simp [T, L, M, Matrix.mulVec_diagonal]
  have hd : L.det = P.vol := by
    simp [L, M, LinearMap.det_toContinuousLinearMap, Matrix.det_diagonal, vol]
  have hderiv : ∀ y ∈ Q n, HasFDerivWithinAt P.T L (Q n) y := by
    intro y _
    rw [he]
    exact (L.hasFDerivAt.const_add P.center).hasFDerivWithinAt
  rw [region, integral_image_eq_integral_abs_det_fderiv_smul volume
    (Q_closed n).measurableSet hderiv P.inj.injOn F]
  simp only [hd, abs_of_pos P.vol_pos, smul_eq_mul]

theorem mass_le {f : Density n} (hf : IsLaw f) : P.mass f ≤ 1 := by
  exact le_trans (setIntegral_le_integral hf.integrable (Eventually.of_forall hf.nonneg))
    hf.mass.le

theorem inner_onCube (f : Density n) : OnCube (P.inner f) := by
  intro y hy
  exact indicator_of_notMem hy _

theorem inner_eq {f : Density n} {y : V n} (hy : y ∈ Q n) :
    P.inner f y = (P.vol / P.mass f) * f (P.T y) := indicator_of_mem hy _

theorem inner_mass {f : Density n} (hp : 0 < P.mass f) : (∫ y, P.inner f y) = 1 := by
  rw [inner, integral_indicator (Q_closed n).measurableSet, integral_const_mul, div_mul_eq_mul_div,
    ← integral_const_mul, ← P.integral]
  exact div_self hp.ne'

theorem inner_law {f : Density n} (hf : IsLaw f) (hp : 0 < P.mass f) : IsLaw (P.inner f) := by
  have h0 := div_pos P.vol_pos hp
  have hn : ∀ y, 0 ≤ P.inner f y := by
    intro y
    by_cases hy : y ∈ Q n
    · rw [P.inner_eq hy]
      exact mul_nonneg h0.le (hf.nonneg _)
    rw [P.inner_onCube f _ hy]
  have pos : ∀ y, 0 < P.inner f y ↔ y ∈ Q n ∧ 0 < f (P.T y) := by
    intro y
    by_cases hy : y ∈ Q n
    · rw [P.inner_eq hy, mul_pos_iff_of_pos_left h0]
      simp [hy]
    simp [P.inner_onCube f y hy, hy]
  have hcv : Convex ℝ {y | 0 < P.inner f y} := by
    intro y hy w hw a b ha hb h
    obtain ⟨hy1,hy2⟩ := (pos _).mp hy
    obtain ⟨hw1,hw2⟩ := (pos _).mp hw
    refine (pos _).mpr ⟨Q_convex n hy1 hw1 ha hb h, ?_⟩
    rw [P.affine _ _ _ _ h]
    exact hf.concave.1 hy2 hw2 ha hb h
  refine ⟨hn, P.inner_mass hp, ?_, hcv, ?_⟩
  · intro x b hb
    have hb0 := lt_of_le_of_lt (hn x) hb
    by_cases hx : x ∈ Q n
    · rw [P.inner_eq hx] at hb
      have hh := hf.upper (P.T x) _ ((lt_div_iff₀' h0).mpr hb)
      filter_upwards [P.continuous_T.continuousAt.eventually hh] with y hy
      by_cases hy' : y ∈ Q n
      · rw [P.inner_eq hy']
        exact (lt_div_iff₀' h0).mp hy
      rw [P.inner_onCube _ _ hy']
      exact hb0
    filter_upwards [(Q_closed n).isOpen_compl.mem_nhds hx] with y hy
    rw [P.inner_onCube _ _ hy]
    exact hb0
  · intro x hx y hy a b ha hb h
    obtain ⟨hx1,hx2⟩ := (pos _).mp hx
    obtain ⟨hy1,hy2⟩ := (pos _).mp hy
    obtain ⟨hz1,hz2⟩ := (pos _).mp (hcv hx hy ha hb h)
    dsimp only
    rw [P.inner_eq hx1, P.inner_eq hy1, P.inner_eq hz1, Real.log_mul h0.ne' hx2.ne',
      Real.log_mul h0.ne' hy2.ne', Real.log_mul h0.ne' hz2.ne', P.affine _ _ _ _ h]
    have hl := hf.concave.2 hx2 hy2 ha hb h
    simp only [smul_eq_mul] at hl ⊢
    linarith only [hl, congrArg (fun u => u * Real.log (P.vol / P.mass f)) h]

end Box


def rootProduct (f : Density n) (x : V n) := Real.sqrt (f x) * Real.sqrt (cube n x)

theorem root_nonneg (f : Density n) (x : V n) : 0 ≤ rootProduct f x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem root_int {f : Density n} (hf : IsLaw f) : Integrable (rootProduct f) := by
  refine (hf.integrable.add (cube_integrable n)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hf.integrable.aemeasurable.sqrt.mul (cube_integrable n).aemeasurable.sqrt).aestronglyMeasurable
  rw [Real.norm_of_nonneg (root_nonneg _ _), Pi.add_apply]
  unfold rootProduct
  nlinarith [sq_nonneg (Real.sqrt (f x) - Real.sqrt (cube n x)),
    Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (cube_nonneg x), hf.nonneg x, cube_nonneg x]

theorem J_eq {f : Density n} (hf : IsLaw f) : J f = 2 - 2 * ∫ x, rootProduct f x := by
  have he : ∀ x, (Real.sqrt (f x) - Real.sqrt (cube n x))^2 =
      f x + cube n x - 2 * rootProduct f x := by
    intro x
    unfold rootProduct
    rw [sub_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (cube_nonneg x)]
    ring
  have hi : Integrable (fun x => f x + cube n x) := hf.integrable.add (cube_integrable _)
  simp only [J, he, integral_sub hi ((root_int hf).const_mul 2),
    integral_add hf.integrable (cube_integrable n), hf.mass, cube_mass, integral_const_mul]
  ring

namespace Box
variable (P : Box n)

theorem integral_inner (f W : Density n) (hp : 0 < P.mass f) :
    (∫ x in P.region, W x * f x) = P.mass f * ∫ y, W (P.T y) * P.inner f y := by
  rw [P.integral]
  have he : (fun y => W (P.T y) * P.inner f y) =
      (Q n).indicator (fun y => W (P.T y) * P.inner f y) := by
    ext y
    by_cases hy : y ∈ Q n
    · rw [indicator_of_mem hy]
    rw [indicator_of_notMem hy, P.inner_onCube _ _ hy, mul_zero]
  rw [he, integral_indicator (Q_closed n).measurableSet, ← integral_const_mul]
  refine setIntegral_congr_fun (Q_closed n).measurableSet fun y hy => ?_
  rw [P.inner_eq hy]
  field_simp

theorem root_inner {f : Density n} (hp : 0 < P.mass f) :
    (∫ x in P.region, rootProduct f x) =
      Real.sqrt (P.mass f * P.vol) * ∫ y, rootProduct (P.inner f) y := by
  have he : rootProduct (P.inner f) = (Q n).indicator (rootProduct (P.inner f)) := by
    ext y
    by_cases hy : y ∈ Q n
    · rw [indicator_of_mem hy]
    rw [indicator_of_notMem hy, rootProduct, P.inner_onCube _ _ hy]
    simp
  rw [P.integral, he, integral_indicator (Q_closed n).measurableSet, ← integral_const_mul]
  refine setIntegral_congr_fun (Q_closed n).measurableSet fun y hy => ?_
  have hu : cube n (P.T y) = cube n y := by
    simp only [cube, uniform, indicator_of_mem (P.maps hy), indicator_of_mem hy]
  have hv := P.vol_pos
  have hs : Real.sqrt (P.mass f * P.vol) * Real.sqrt (P.vol / P.mass f) = P.vol := by
    rw [← Real.sqrt_mul (by positivity), show P.mass f * P.vol * (P.vol / P.mass f) =
      P.vol ^ 2 by field_simp, Real.sqrt_sq hv.le]
  unfold rootProduct
  rw [P.inner_eq hy, hu, Real.sqrt_mul (div_pos hv hp).le, ← mul_assoc, ← mul_assoc, ← mul_assoc, hs]

/-- Only the lower bound on the affinity inside the box is needed. -/
theorem transfer_J {f : Density n} (hf : IsLaw f) (hp : 0 < P.mass f)
    (hq : 1 - P.loss ≤ P.mass f) :
    J f ≤ P.mass f * J (P.inner f) + 2 * P.loss := by
  have hj := P.inner_law hf hp
  have hn : 0 ≤ J (P.inner f) := integral_nonneg fun _ => sq_nonneg _
  have ha : 0 ≤ ∫ y, rootProduct (P.inner f) y := integral_nonneg (root_nonneg _)
  have h1 := P.root_inner hp
  have h2 : (∫ x in P.region, rootProduct f x) ≤ ∫ x, rootProduct f x :=
    setIntegral_le_integral (root_int hf) (Eventually.of_forall (root_nonneg _))
  have h3 : 1 - P.loss ≤ Real.sqrt (P.mass f * P.vol) := by
    rcases le_total (1 - P.loss) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq h]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hq P.vol_lower h hp.le)
  have hh := mul_le_mul_of_nonneg_right h3 ha
  have ht := mul_le_mul_of_nonneg_right hq hn
  rw [J_eq hf, J_eq hj]
  rw [J_eq hj] at ht
  linarith only [hh, ht, h1, h2]

end Box


def score (x : V n) : ℝ := ∑ i, (3 * x i ^ 2 - 1)

theorem score_int_aux {f : Density n} (hf : IsLaw f) (hc : OnCube f) (i : Fin n) :
    Integrable (fun x => (3 * x i ^ 2 - 1) * f x) ∧
    (∫ x, (3 * x i ^ 2 - 1) * f x) = 3 * second f i - 1 := by
  simp only [sub_mul, mul_assoc, one_mul]
  have hi := (moment_int hf hc i 2).const_mul (3 : ℝ)
  exact ⟨hi.sub hf.integrable, by rw [integral_sub hi hf.integrable, integral_const_mul, hf.mass]; rfl⟩

theorem score_int {f : Density n} (hf : IsLaw f) (hc : OnCube f) :
    Integrable (fun x => score x * f x) := by
  simp only [score, Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ => (score_int_aux hf hc i).1)

theorem score_z {f : Density n} (hf : IsLaw f) (hc : OnCube f) (B : ℝ) :
    z B f = B * meanNorm f ^ 2 - ∫ x, score x * f x := by
  unfold meanNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [score, Finset.sum_mul, integral_finsetSum _ (fun i _ => (score_int_aux hf hc i).1),
    fun i => (score_int_aux hf hc i).2, z, zi_eq hf hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

namespace Box
variable (P : Box n)

def delta (g : Density n) (i : Fin n) : ℝ :=
  3 * (P.center i ^ 2 + 2 * P.center i * (1 - P.l i) * mean g i +
    ((1 - P.l i) ^ 2 - 1) * second g i)

theorem delta_int {g : Density n} (hg : IsLaw g) (hc : OnCube g) (i : Fin n) :
    Integrable (fun y => (3 * (P.T y i)^2 - 1) * g y) ∧
    (∫ y, (3 * (P.T y i)^2 - 1) * g y) = (3 * second g i - 1) + P.delta g i := by
  let a := 3 * P.center i ^ 2 - 1
  let b := 6 * P.center i * (1 - P.l i)
  let d := 3 * (1 - P.l i)^2
  have he : ∀ y, (3 * (P.T y i)^2 - 1) * g y =
      a * g y + b * (y i * g y) + d * (y i ^ 2 * g y) := by
    intro y
    unfold T a b d
    ring
  have h1 : Integrable (fun y => y i * g y) := by simpa using moment_int hg hc i 1
  have h2 := moment_int hg hc i 2
  have h3 : Integrable (fun y => a * g y + b * (y i * g y)) :=
    (hg.integrable.const_mul a).add (h1.const_mul b)
  simp only [he]
  refine ⟨h3.add (h2.const_mul d), ?_⟩
  rw [integral_add h3 (h2.const_mul d), integral_add (hg.integrable.const_mul a)
    (h1.const_mul b), integral_const_mul, integral_const_mul, integral_const_mul, hg.mass]
  unfold delta a b d mean second
  ring

def removedScore (f : Density n) := ∫ x in P.regionᶜ, score x * f x

theorem score_split {f : Density n} (hf : IsLaw f) (hc : OnCube f) (hp : 0 < P.mass f) :
    (∫ x, score x * f x) =
      P.mass f * ((∫ y, score y * P.inner f y) + ∑ i, P.delta (P.inner f) i) +
      P.removedScore f := by
  have hg := P.inner_law hf hp
  have hc' := P.inner_onCube f
  rw [← integral_add_compl P.region_meas (score_int hf hc), P.integral_inner f score hp]
  simp only [score, Finset.sum_mul, integral_finsetSum _ (fun i _ => (P.delta_int hg hc' i).1),
    integral_finsetSum _ (fun i _ => (score_int_aux hg hc' i).1), fun i => (P.delta_int hg hc' i).2,
    fun i => (score_int_aux hg hc' i).2, Finset.sum_add_distrib, removedScore]

theorem delta_le {g : Density n} (i : Fin n) {e : ℝ} (hl : P.loss ≤ e)
    (hm : |mean g i| ≤ e) (hs : 1 - e ≤ 3 * second g i) :
    P.delta g i ≤ (-2 + 12*e) * P.l i := by
  have hl0 := P.l_nonneg i
  have hl1 := P.lt i
  have hle := (P.l_le i).trans hl
  have hc := P.le i
  have he := hl0.trans hle
  have h1 : P.center i ^ 2 ≤ e * P.l i := by
    rw [← sq_abs, sq]
    exact mul_le_mul (hc.trans hle) hc (abs_nonneg _) he
  have h2 : P.center i * (1 - P.l i) * mean g i ≤ e * P.l i := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hl1), mul_comm e]
    exact mul_le_mul (le_trans (mul_le_of_le_one_right (abs_nonneg _) (by linarith)) hc)
      hm (abs_nonneg _) hl0
  have h3 : 3 * (((1 - P.l i)^2 - 1) * second g i) ≤ (-2 + 3*e) * P.l i := by
    have h := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (2 - P.l i) * P.l i from mul_nonneg (by linarith) hl0)
    linarith only [h, mul_le_mul_of_nonneg_right hle hl0, mul_nonneg he (sq_nonneg (P.l i))]
  unfold delta
  linarith only [h1, h2, h3]

end Box


end Affinity
end Diagonal
