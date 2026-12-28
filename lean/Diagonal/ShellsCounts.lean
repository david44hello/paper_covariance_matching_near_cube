-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchSections
public import Diagonal.EscapeJoint
public import Diagonal.OneDimProjection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}


/-- Cauchy on a restricted count. Pair probabilities can be bounded on the
whole space. The event may have zero mass. -/
theorem count_bound {f : Density n} (hf : IsLaw f) (E : Set (V n))
    (A : Fin n → Set (V n)) (hm : ∀ i, MeasurableSet (A i))
    {w : V n} (hw : ∀ i, 0 ≤ w i) {L : ℝ} (hL : 0 ≤ L)
    (hpair : ∀ i j, i ≠ j → (∫ x in A i ∩ A j, f x) ≤ L * w i * w j) :
    (∑ i, ∫ x in A i ∩ E, f x)^2 ≤
      (∫ x in E, f x) * ((∑ i, ∫ x in A i, f x) + L * (∑ i, w i)^2) := by
  let N (x : V n) := ∑ i, (A i).indicator (fun _ => (1:ℝ)) x
  have mul (g : Density n) (x : V n) : N x * g x = ∑ i, (A i).indicator g x := by
    unfold N
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ A i <;> simp [h]
  have int {g : Density n} (hg : Integrable g) : Integrable (fun x => N x * g x) := by
    simp_rw [mul]
    exact integrable_finsetSum _ fun i _ => hg.indicator (hm i)
  have sum (S : Set (V n)) {g : Density n} (hg : Integrable g) :
      (∫ x in S, N x * g x) = ∑ i, ∫ x in A i ∩ S, g x := by
    simp_rw [mul]
    rw [integral_finsetSum _ fun i _ => (hg.indicator (hm i)).integrableOn]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator (hm i), Measure.restrict_restrict (hm i)]
  have h2 : (∫ x, N x * (N x * f x)) ≤
      (∑ i, ∫ x in A i, f x) + L * (∑ i, w i)^2 := by
    rw [← setIntegral_univ, sum _ (int hf.integrable), sq, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inter_univ, sum _ hf.integrable]
    have hd : (∫ x in A i, f x) =
        ∑ j : Fin n, if i = j then (∫ x in A i, f x) else 0 := by simp
    conv_rhs => lhs; rw [hd]
    rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte, inter_self]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hL (hw i)) (hw i))
    simp only [h, ↓reduceIte, zero_add]
    rw [mul_right_comm]
    exact hpair j i (Ne.symm h)
  let m := ∫ x in E, f x
  let u := ∫ x in E, N x * f x
  rw [← sum E hf.integrable]
  have hm0 : 0 ≤ m := integral_nonneg hf.nonneg
  rcases hm0.eq_or_lt with hz|hp
  · have hzero := (integral_eq_zero_iff_of_nonneg hf.nonneg hf.integrable.integrableOn).mp hz.symm
    have hu : u = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hzero] with x hx
      simp [show f x = 0 from hx]
    change u^2 ≤ m * _
    rw [hu, ← hz]
    norm_num
  have h := integral_mono (((int hf.integrable).integrableOn (s := E)).const_mul (2*m*u))
    ((((int (int hf.integrable)).integrableOn).const_mul (m^2)).add
      (hf.integrable.integrableOn.const_mul (u^2))) (by
        intro x
        simp only [Pi.add_apply]
        nlinarith only [mul_nonneg (sq_nonneg (m * N x - u)) (hf.nonneg x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add ((int (int hf.integrable)).integrableOn.const_mul _)
    (hf.integrable.integrableOn.const_mul _), integral_const_mul, integral_const_mul] at h
  have h3 := setIntegral_le_integral (s := E) (int (int hf.integrable))
    (Eventually.of_forall (fun x => by
      change 0 ≤ N x * (N x * f x)
      rw [← mul_assoc, ← sq]
      exact mul_nonneg (sq_nonneg _) (hf.nonneg x)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h3.trans h2) hm0)
  apply le_of_mul_le_mul_left _ hp
  unfold m u at *
  linarith only [h]


open Affinity
def cyl (i : Fin n) (S : Set ℝ) : Set (V n) := {x | x i ∈ S}

theorem cyl_meas (i : Fin n) {S : Set ℝ} (hs : MeasurableSet S) :
    MeasurableSet (cyl i S) := (measurable_pi_apply i) hs

theorem cyl_int (i : Fin (n+1)) {f : Density (n+1)} (hf : Integrable f)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in cyl i S, f x) = ∫ t in S, marginal f i t := by
  rw [← integral_indicator (cyl_meas i hs), integrate_split (hf.indicator (cyl_meas i hs)) i,
    ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ S <;> simp [sectionAt, marginal, indicator, cyl, ht]

theorem cube_cyl (i : Fin (n+1)) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in cyl i S, cube _ x) = ∫ t in S, line t := by
  rw [cyl_int i (cube_integrable _) hs]
  simp only [marginal, sectionAt, cube_split, integral_const_mul, cube_mass, mul_one]

theorem cube_cyl_pair (i j : Fin (n+1)) (hij : i ≠ j)
    {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T) :
    (∫ x in cyl i S ∩ cyl j T, cube _ x) = (∫ t in S, line t) * ∫ t in T, line t := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    rw [← setIntegral_indicator (cyl_meas _ ht),
      cyl_int i ((cube_integrable _).indicator (cyl_meas _ ht)) hs, ← cube_cyl k ht,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [marginal]
    rw [← integral_indicator (cyl_meas k ht), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have he : (i.insertNth t y : V (m+1+1)) ∈ cyl (i.succAbove k) T ↔ y ∈ cyl k T := by
      change (i.insertNth t y : V (m+1+1)) (i.succAbove k) ∈ T ↔ y k ∈ T
      rw [Fin.insertNth_apply_succAbove]
    by_cases hy : y ∈ cyl k T
    · simp only [sectionAt, indicator_of_mem (he.mpr hy), indicator_of_mem hy, cube_split]
    simp only [sectionAt, indicator_of_notMem (mt he.mp hy), indicator_of_notMem hy, mul_zero]

variable {K : Set (V (n+1))}

def miss (K : Set (V (n+1))) := Kᶜ.indicator (cube (n+1))
def low (K : Set (V (n+1))) (i : Fin (n+1)) :=
  {t : ℝ | 1/8 < marginal (miss K) i t}
def lost (K : Set (V (n+1))) (i : Fin (n+1)) := ∫ t in low K i, line t
def span (K : Set (V (n+1))) (i : Fin (n+1)) := lost K i + coordEscape (uniform K) i

theorem lost_nn (i : Fin (n+1)) : 0 ≤ lost K i :=
  integral_nonneg fun t => by unfold line; split <;> norm_num

theorem span_nn (hK : Body K) (i : Fin (n+1)) : 0 ≤ span K i :=
  add_nonneg (lost_nn _) (Escape.coord_nn hK.isLaw _)

theorem low_meas (hK : Body K) (i : Fin (n+1)) : MeasurableSet (low K i) := by
  have hm : Measurable (miss K) :=
    (cube_isLaw _).upper.measurable.indicator hK.1.measurableSet.compl
  exact measurableSet_lt measurable_const
    (hm.comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem low_count (hK : Body K) (hv : volume.real K = 2^(n+1)) :
    ((∑ i, lost K i)/4)^2 ≤ tv (uniform K) (cube _) *
      ((∑ i, lost K i) + (∑ i, lost K i)^2) := by
  let A := fun i => cyl i (low K i)
  have hm (i) := cyl_meas i (low_meas hK i)
  have h := count_bound (cube_isLaw _) Kᶜ A hm (w := lost K) lost_nn zero_le_one
    (fun i j hij => by rw [one_mul]; exact (cube_cyl_pair i j hij (low_meas hK i)
      (low_meas hK j)).le)
  have ha (i) : (∫ x in A i, cube _ x) = lost K i := cube_cyl i (low_meas hK i)
  have he : (∫ x in Kᶜ, cube _ x) = tv (uniform K) (cube _) := by
    rw [← missing_fraction hK hv, cube, uniform, setIntegral_indicator (Q_body _).1.measurableSet, inter_comm,
      setIntegral_const, smul_eq_mul, volume_Q]
    rfl
  simp_rw [ha, he, one_mul] at h
  refine le_trans (pow_le_pow_left₀ (by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => lost_nn _) (by norm_num)) ?_ 2) h
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lost, ← integral_div, ← setIntegral_indicator hK.1.measurableSet.compl,
    cyl_int i ((cube_integrable _).indicator hK.1.measurableSet.compl) (low_meas hK i)]
  have hi : Integrable (miss K) := (cube_integrable _).indicator hK.1.measurableSet.compl
  have hj : Integrable (marginal (miss K) i) :=
    ((split_integrable_iff _ i).mpr hi).integral_prod_left
  refine integral_mono_ae (line_integrable.integrableOn.div_const _) hj.integrableOn ?_
  filter_upwards [ae_restrict_mem (low_meas hK i)] with t ht
  change (1:ℝ)/8 < marginal (miss K) i t at ht
  change line t / 4 ≤ marginal (miss K) i t
  unfold line
  split <;> linarith

theorem excess_count (hK : Body K) {C : ℝ} (hC : 1 ≤ C)
    (hj : ∀ i j, i ≠ j → (∫ x in Escape.tail i ∩ Escape.tail j, uniform K x) ≤
      C * span K i * span K j) :
    (Escape.total (uniform K))^2 ≤ C * tv (uniform K) (cube _) *
      (Escape.total (uniform K) + C * (∑ i, span K i)^2) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h := count_bound hK.isLaw (Q _)ᶜ Escape.tail Escape.measurableTail
    (span_nn hK) hC0 hj
  simp_rw [inter_eq_self_of_subset_left (Escape.tail_out _)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (Escape.escape_le_tv hK.isLaw).trans (le_mul_of_one_le_left (tv_nonneg _ _) hC)
  · exact add_nonneg (Finset.sum_nonneg fun i _ => Escape.coord_nn hK.isLaw i)
      (mul_nonneg hC0 (sq_nonneg _))

end Diagonal.Match.Shells
