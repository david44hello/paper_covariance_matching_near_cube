-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchAffine
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

open LogConcaveEntropy278.Affine (mat mat_apply transform)

def row (A : Mat n) (i : Fin n) : ℝ := Real.sqrt (∑ j, A i j ^ 2)

def rows (A : Mat n) : ℝ := ∑ i, row A i

theorem row_norm (A : Mat n) (i : Fin n) :
    row A i = ‖(WithLp.toLp 2 (fun j => A i j) : EuclideanSpace ℝ (Fin n))‖ := by
  simp [row, EuclideanSpace.norm_eq]

theorem entry_row (X : Mat n) (i j : Fin n) : |X i j| ≤ row X i := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  exact Finset.single_le_sum (f := fun j => X i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem rows_nonneg (X : Mat n) : 0 ≤ rows X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem row_mul (X Y : Mat n) (i : Fin n) :
    row (X * Y) i ≤ row X i * rows Y := by
  let v := fun j => (WithLp.toLp 2 (fun k => Y j k) : EuclideanSpace ℝ (Fin n))
  have he : (WithLp.toLp 2 (fun j => (X * Y) i j) : EuclideanSpace ℝ (Fin n)) =
      ∑ j, X i j • v j := by
    ext l
    simp [v, Matrix.mul_apply]
  rw [row_norm, he, rows, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, row_norm Y j]
  exact mul_le_mul_of_nonneg_right (entry_row _ _ _) (norm_nonneg _)

theorem inverse_rows (A : Frame n) (hs : rows (mat A - 1) ≤ 1/2) :
    rows (mat A.symm - 1) ≤ 2 * rows (mat A - 1) := by
  let X := mat A - 1
  let Y := mat A.symm - 1
  have hmul : mat A * mat A.symm = 1 := by
    unfold mat
    rw [← LinearMap.toMatrix'_comp]
    have he : (A : V n →ₗ[ℝ] V n).comp A.symm.toLinearMap = LinearMap.id := by
      ext x i
      simp
    rw [he, LinearMap.toMatrix'_id]
  have he : Y = -(X + X * Y) := by
    unfold X Y
    rw [Matrix.sub_mul, Matrix.mul_sub, hmul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hr (i : Fin n) : row Y i ≤ row X i + row X i * rows Y := by
    have he' : (WithLp.toLp 2 (fun j => Y i j) : EuclideanSpace ℝ (Fin n)) =
        -((WithLp.toLp 2 (fun j => X i j)) + WithLp.toLp 2 (fun j => (X * Y) i j)) := by
      ext j
      exact congrArg (fun M : Mat n => M i j) he
    rw [row_norm, he', norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [← row_norm, ← row_norm]
    exact add_le_add_right (row_mul _ _ _) _
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hu
  change rows Y ≤ rows X + rows X * rows Y at hu
  change rows X ≤ _ at hs
  change rows Y ≤ 2 * rows X
  linarith [mul_le_mul_of_nonneg_right hs (rows_nonneg Y)]

theorem cube_product_int {g : Density n} (hg : Continuous g) :
    Integrable (fun y => g y * cube n y) := by
  have hi : IntegrableOn (fun y => g y * (volume.real (Q n))⁻¹) (Q n) :=
    (hg.mul continuous_const).continuousOn.integrableOn_compact (Q_body _).1
  have he : (fun y => g y * cube n y) =
      (Q n).indicator (fun y => g y * (volume.real (Q n))⁻¹) := by
    ext x
    by_cases hx : x ∈ Q n <;> simp [cube, uniform, hx]
  rw [he]
  exact hi.integrable_indicator (Q_body _).1.measurableSet

def lin (a : V n) (y : V n) := ∑ j, a j * y j

theorem lin_cont (a : V n) : Continuous (lin a) := by
  unfold lin
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply _)

theorem cube_second (a : V n) :
    (∫ y, lin a y ^ 2 * cube n y) = (∑ i, a i ^ 2) / 3 := by
  let f := fun (i j : Fin n) (y : V n) => (a i * a j) * (y i * y j * cube n y)
  have hi (i j) : Integrable (f i j) :=
    (cube_product_int (g := fun y : V n => y i * y j) (by fun_prop)).const_mul _
  have he (y) : lin a y ^ 2 * cube n y = ∑ i, ∑ j, f i j y := by
    unfold lin f
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  have hc (j) : (∫ y, y i * y j * cube n y) = cov (cube n) i j := by
    simp only [cov, Matrix.of_apply, show mean (cube n) = 0 from cube_centered n, sub_zero]
  unfold f
  simp_rw [integral_const_mul, hc, cube_cov, Matrix.diagonal_apply, mul_ite, mul_zero]
  simp [sq, div_eq_mul_inv]

theorem cube_first_abs (a : V n) :
    (∫ y, |lin a y| * cube n y) ≤ Real.sqrt (∑ i, a i ^ 2) := by
  let r := (∫ y, |lin a y| * cube n y)
  have h1 := cube_product_int (lin_cont a).abs
  have h2 : Integrable (fun y => lin a y ^ 2 * cube n y) :=
    cube_product_int ((lin_cont a).pow 2)
  have hc := cube_isLaw n
  have he : ∀ y, 2 * r * (|lin a y| * cube n y) ≤
      lin a y ^ 2 * cube n y + r ^ 2 * cube n y := by
    intro y
    have ht : 2 * r * |lin a y| ≤ lin a y ^ 2 + r ^ 2 := by
      nlinarith [sq_nonneg (r - |lin a y|), sq_abs (lin a y)]
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right ht (hc.nonneg y)
  have ht := integral_mono (h1.const_mul (2*r)) (h2.add (hc.integrable.const_mul (r^2))) he
  simp only [Pi.add_apply] at ht
  rw [integral_const_mul, integral_add h2 (hc.integrable.const_mul _),
    cube_second, integral_const_mul, hc.mass] at ht
  change 2 * r * r ≤ (∑ i, a i ^ 2) / 3 + r ^ 2 * 1 at ht
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  change r^2 ≤ _
  nlinarith

theorem interval_layer {g : ℝ → ℝ} {E c : ℝ} (he : 0 ≤ E) (hc : 0 ≤ c)
    (h0 : ∀ t, 0 ≤ g t) (h1 : ∀ t, g t ≤ c)
    (h2 : ∀ t, 1 < |t| → g t = 0) (h3 : ∀ t, |t| ≤ 1 - E → g t = 0) :
    (∫ t, g t) ≤ 2 * E * c := by
  let u := fun b : ℝ => (Icc (-b) b).indicator (fun _ => c)
  have hu (b : ℝ) : Integrable (u b) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have h : ∀ t, g t ≤ u 1 t - u (1-E) t := by
    intro t
    by_cases hi : |t| ≤ 1 - E
    · unfold u
      rw [h3 t hi, indicator_of_mem (abs_le.mp (hi.trans (by linarith))),
        indicator_of_mem (abs_le.mp hi), sub_self]
    have hi' : t ∉ Icc (-(1-E)) (1-E) := mt abs_le.mpr hi
    unfold u
    rw [indicator_of_notMem hi', sub_zero]
    rcases le_or_gt |t| 1 with ht|ht
    · rw [indicator_of_mem (abs_le.mp ht)]
      exact h1 t
    · rw [h2 t ht, indicator_of_notMem (mt abs_le.mpr ht.not_ge)]
  have hi := integral_mono_of_nonneg (μ := volume) (Eventually.of_forall h0)
    ((hu 1).sub (hu (1-E))) (Eventually.of_forall h)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hu 1) (hu (1-E))] at hi
  unfold u at hi
  rw [Box.integral_indicator_Icc_const, Box.integral_indicator_Icc_const,
    max_eq_left zero_le_one] at hi
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (1-E) 0) hc]

def face (A : Frame n) (i : Fin n) : Density n :=
  {x | 1 < |A x i|}.indicator (cube n)

theorem face_nonneg (A : Frame n) (i : Fin n) (x : V n) : 0 ≤ face A i x :=
  indicator_nonneg (fun y _ => (cube_isLaw n).nonneg y) x

theorem face_int (A : Frame n) (i : Fin n) : Integrable (face A i) := by
  have hm : Continuous (fun x => A x i) :=
    (continuous_apply i).comp A.toContinuousLinearEquiv.continuous
  exact (cube_isLaw n).integrable.indicator (measurableSet_lt measurable_const hm.abs.measurable)

def off (X : Mat (n+1)) (i : Fin (n+1)) : V n := fun j => X i (i.succAbove j)

def insert (i : Fin (n+1)) (t : ℝ) (x : V n) : V (n+1) :=
  Fin.insertNth (α := fun _ => ℝ) i t x

theorem insert_mem (i : Fin (n+1)) (t : ℝ) (x : V n) :
    insert i t x ∈ Q (n+1) ↔ |t| ≤ 1 ∧ x ∈ Q n := by
  unfold Q insert
  simp only [mem_ofPred_eq, i.forall_iff_succAbove, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

theorem insert_image (A : Frame (n+1)) (i : Fin (n+1)) (t : ℝ) (x : V n) :
    A (insert i t x) i = t + (mat A - 1) i i * t + lin (off (mat A - 1) i) x := by
  have ht (j : Fin n) : i ≠ i.succAbove j := (i.succAbove_ne j).symm
  rw [mat_apply, Fin.sum_univ_succAbove _ i]
  simp only [insert, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    lin, off, Matrix.sub_apply, Matrix.one_apply, ht, ↓reduceIte, sub_zero]
  ring

theorem slice_face (A : Frame (n+1)) (i : Fin (n+1)) (x : V n) :
    (∫ t : ℝ, face A i (insert i t x)) ≤
      (|(mat A - 1) i i| + |lin (off (mat A - 1) i) x|) * cube n x := by
  let X := mat A - 1
  let e := |X i i| + |lin (off X i) x|
  have hx0 := (cube_isLaw n).nonneg x
  rw [show (|(mat A - 1) i i| + |lin (off (mat A - 1) i) x|) * cube n x =
      2 * e * (cube n x / 2) by unfold e X; ring]
  refine interval_layer (by unfold e; positivity) (by positivity) (fun t => face_nonneg _ _ _)
    ?_ ?_ ?_
  · intro t
    have h : face A i (insert i t x) ≤ cube (n+1) (insert i t x) := by
      unfold face
      by_cases hm : insert i t x ∈ {z | 1 < |A z i|}
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]
        exact (cube_isLaw _).nonneg _
    refine h.trans ?_
    by_cases hz : insert i t x ∈ Q (n+1)
    · rw [cube_eq_on hz, cube_eq_on ((insert_mem i t x).mp hz).2, pow_succ]
      exact le_of_eq (by ring)
    · rw [cube_off_Q _ hz]; positivity
  · intro t ht
    have hz : insert i t x ∉ Q (n+1) := fun h => ht.not_ge ((insert_mem i t x).mp h).1
    unfold face
    simp [indicator, cube_off_Q _ hz]
  · intro t ht
    have he : 0 ≤ e := by unfold e; positivity
    have ht' : |t| ≤ 1 := by linarith
    have h : |A (insert i t x) i| ≤ 1 := by
      rw [insert_image]
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_left ht' (abs_nonneg (X i i))
      unfold e X at ht
      unfold X at hh
      linarith
    exact indicator_of_notMem h.not_gt _

theorem face_estimate (A : Frame (n+1)) (i : Fin (n+1)) :
    (∫ x, face A i x) ≤ 2 * row (mat A - 1) i := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hi : Integrable (fun z : ℝ × V n => face A i (insert i z.1 z.2)) (volume.prod volume) :=
    h.integrable_comp_of_integrable (face_int _ _)
  have he : (∫ x, face A i x) = ∫ y : V n, ∫ t : ℝ, face A i (insert i t y) := by
    rw [← h.integral_comp']
    exact integral_prod_symm _ hi
  rw [he]
  let X := mat A - 1
  let a := off X i
  have hu : Integrable (fun y => (|X i i| + |lin a y|) * cube n y) :=
    cube_product_int (continuous_const.add (lin_cont a).abs)
  have hb := integral_mono_of_nonneg (μ := volume)
    (f := fun y : V n => ∫ t : ℝ, face A i (insert i t y))
    (Eventually.of_forall fun y => integral_nonneg (fun t => face_nonneg _ _ _))
    hu (Eventually.of_forall (slice_face A i))
  refine hb.trans ?_
  simp_rw [add_mul]
  rw [integral_add ((cube_isLaw n).integrable.const_mul _) (cube_product_int (lin_cont a).abs),
    integral_const_mul, (cube_isLaw _).mass, mul_one]
  have h1 : Real.sqrt (∑ j, a j ^ 2) ≤ row X i := by
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_succAbove (fun j => X i j ^ 2) i]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [two_mul]
  exact add_le_add (entry_row X i i) ((cube_first_abs a).trans h1)

theorem escape_rows (A : Frame n) :
    escape (reference A) ≤ 2 * rows (mat A - 1) := by
  cases n with
  | zero =>
    have hz : Q 0 = univ := by ext x; simp [Q]
    simp [escape, hz, rows]
  | succ n =>
    let S := {x : V (n+1) | A x ∉ Q (n+1)}
    let F := (Q (n+1))ᶜ.indicator (fun _ => (1 : ℝ))
    have he : escape (reference A) = ∫ x, S.indicator (cube (n+1)) x := by
      have h := LogConcaveEntropy278.Affine.integral_mul_transform A 0 (cube _) F
      have h1 : (fun y => F y * transform A 0 (cube (n+1)) y) =
          (Q (n+1))ᶜ.indicator (reference A) := by
        ext x
        rw [reference_transform]
        by_cases hx : x ∈ Q (n+1) <;> simp [F, hx]
      have h2 : (fun x => F (A x + 0) * cube (n+1) x) = S.indicator (cube (n+1)) := by
        ext x
        by_cases hx : A x ∈ Q (n+1) <;> simp [S, F, hx]
      rw [h1, h2, integral_indicator (Q_body _).1.measurableSet.compl] at h
      exact h
    have hs (x : V (n+1)) : S.indicator (cube (n+1)) x ≤ ∑ i, face A i x := by
      by_cases hx : x ∈ S
      · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, |A x i| ≤ 1 from hx)
        rw [indicator_of_mem hx]
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => face A j x)
          (fun j _ => face_nonneg _ _ _) (Finset.mem_univ i))
        exact (indicator_of_mem (show x ∈ {z | 1 < |A z i|} from not_le.mp hi) (cube _)).ge
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun _ _ => face_nonneg _ _ _
    rw [he]
    have hu := integral_mono_of_nonneg (μ := volume) (f := S.indicator (cube (n+1)))
      (Eventually.of_forall fun x => indicator_nonneg (fun y _ => (cube_isLaw _).nonneg y) x)
      (integrable_finsetSum Finset.univ (fun i _ => face_int A i))
      (Eventually.of_forall hs)
    rw [integral_finsetSum _ (fun i _ => face_int A i)] at hu
    rw [rows, Finset.mul_sum]
    exact hu.trans (Finset.sum_le_sum (fun i _ => face_estimate A i))

theorem uniform_tv_exit {K L : Set (V n)} (hK : IsLaw (uniform K)) (hL : IsLaw (uniform L))
    (hm : MeasurableSet K) (h : (volume.real L)⁻¹ ≤ (volume.real K)⁻¹) :
    tv (uniform K) (uniform L) = ∫ x in Kᶜ, uniform L x := by
  have he : (fun x => min (uniform K x) (uniform L x)) = K.indicator (uniform L) := by
    funext x
    by_cases hk : x ∈ K
    · rw [indicator_of_mem hk]
      apply min_eq_right
      unfold uniform
      rw [indicator_of_mem hk]
      by_cases hl : x ∈ L
      · rw [indicator_of_mem hl]
        exact h
      · rw [indicator_of_notMem hl]
        positivity
    · rw [indicator_of_notMem hk, show uniform K x = 0 by simp [uniform, hk],
        min_eq_left (hL.nonneg _)]
  rw [tv_overlap hK hL, he, integral_indicator hm]
  have hi := integral_add_compl hm hL.integrable
  rw [hL.mass] at hi
  linarith

theorem reference_tv_le (A : Frame n) :
    tv (cube n) (reference A) ≤ max (escape (reference A)) (escape (reference A.symm)) := by
  rcases le_total (volume.real (A '' Q n))⁻¹ (volume.real (Q n))⁻¹ with h|h
  · refine le_max_of_le_left ?_
    exact (uniform_tv_exit (K := Q n) (L := A '' Q n) (cube_isLaw n) (reference_isLaw _)
      (Q_body n).1.measurableSet h).le
  · refine le_max_of_le_right ?_
    have ht := uniform_tv_exit (K := A '' Q n) (L := Q n) (reference_isLaw A)
      (cube_isLaw n) (measurable_frame A) h
    have he : tv (cube n) (reference A) = tv (reference A) (cube n) := by
      unfold tv
      simp_rw [abs_sub_comm (cube n _) (reference A _)]
    rw [he, reference_transform A.symm, escape_pull]
    exact ht.le

/-- Upper row estimate, with an explicit absolute constant, for every frame. -/
theorem row_estimate : RowEstimate 4 := by
  intro n _ A
  change tv (cube n) (reference A) ≤ 4 * rows (mat A - 1)
  rcases le_or_gt (rows (mat A - 1)) (1/2) with h|h
  · refine (reference_tv_le A).trans (max_le ?_ ?_)
    · linarith [escape_rows A, rows_nonneg (mat A - 1)]
    · linarith [escape_rows A.symm, inverse_rows A h]
  · linarith [tv_le_one (cube_isLaw n) (reference_isLaw A)]

end Match
end Diagonal

