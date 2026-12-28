-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! §10. We index first exits by coordinate and sign. Both pieces of an
unsigned exit must be retained, since only the signed pieces are convex. -/

def tail (i : Fin n) : Set (V n) := {x | 1 < |x i|}

def face (a : Fin n × Bool) : Set (V n) :=
  {x | (if a.2 then 1 < x a.1 else x a.1 < -1) ∧ ∀ j < a.1, |x j| ≤ 1}

theorem closedQ (n : ℕ) : IsClosed (Q n) := by
  unfold Q
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const

theorem measurableTail (i : Fin n) : MeasurableSet (tail i) :=
  measurableSet_lt measurable_const (measurable_pi_apply i).abs

theorem measurableFace (a : Fin n × Bool) : MeasurableSet (face a) := by
  unfold face
  rw [ofPred_and, ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => ?_)
  · cases h : a.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurableSet_lt (measurable_pi_apply _) measurable_const
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _).abs measurable_const

theorem convexFace (a : Fin n × Bool) : Convex ℝ (face a) := by
  intro x hx y hy u v hu hv huv
  refine ⟨?_, fun j hj => ?_⟩
  · have hx' := hx.1
    have hy' := hy.1
    cases h : a.2 <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hx' hy' ⊢
    · rcases hu.eq_or_lt with rfl | hu'
      · simp_all
      nlinarith [mul_lt_mul_of_pos_left hx' hu', mul_le_mul_of_nonneg_left hy'.le hv]
    · rcases hu.eq_or_lt with rfl | hu'
      · simp_all
      nlinarith [mul_lt_mul_of_pos_left hx' hu', mul_le_mul_of_nonneg_left hy'.le hv]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 j hj) hu, mul_le_mul_of_nonneg_left (hy.2 j hj) hv]

theorem face_tail (a : Fin n × Bool) : face a ⊆ tail a.1 := by
  intro x hx
  rcases hx with ⟨h, _⟩
  change 1 < |x a.1|
  rw [lt_abs]
  split at h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem tail_out (i : Fin n) : tail i ⊆ (Q n)ᶜ :=
  fun _ hx h => not_lt.mpr (h i) hx

theorem first_exit {x : V n} (hx : x ∉ Q n) : ∃! a, x ∈ face a := by
  let s := Finset.univ.filter fun i => 1 < |x i|
  have hs : s.Nonempty := by
    simp only [Q, mem_ofPred_eq, not_forall, not_le] at hx
    simpa [s, Finset.Nonempty] using hx
  let i := s.min' hs
  have hi : 1 < |x i| := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have minimal (j : Fin n) (hj : 1 < |x j|) : i ≤ j :=
    s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨(i, decide (1 < x i)), ⟨?_, fun j hj => le_of_not_gt fun h =>
    (not_le_of_gt hj) (minimal j h)⟩, ?_⟩
  · simp only [decide_eq_true_eq]
    split
    · assumption
    · rcases lt_abs.mp hi with h | h <;> linarith
  · rintro ⟨j, b⟩ hj
    have hji : j ≤ i := le_of_not_gt fun h => not_lt_of_ge (hj.2 i h) hi
    have he : i = j := le_antisymm (minimal j (face_tail _ hj)) hji
    subst j
    have h := hj.1
    cases b <;> simp at h ⊢ <;> linarith

theorem sum_faces (g : Density n) (hg : Integrable g) :
    (∑ a : Fin n × Bool, ∫ x in face a, g x) = ∫ x in (Q n)ᶜ, g x := by
  simp_rw [← integral_indicator (measurableFace _)]
  rw [← integral_finsetSum _ (fun a _ => hg.indicator (measurableFace a)),
    ← integral_indicator (closedQ n).measurableSet.compl]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Q n
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hx)]
    exact Finset.sum_eq_zero fun a _ => indicator_of_notMem
      (fun ha => tail_out _ (face_tail a ha) hx) _
  obtain ⟨a, ha, hu⟩ := first_exit hx
  rw [Finset.sum_eq_single a, indicator_of_mem ha, indicator_of_mem (mem_compl hx)]
  · exact fun b _ hba => indicator_of_notMem (fun hb => hba (hu b hb)) _
  · simp

theorem sum_face_mass (hf : IsLaw f) :
    (∑ a : Fin n × Bool, ∫ x in face a, f x) = escape f :=
  sum_faces f hf.integrable

theorem escape_nn (hf : IsLaw f) : 0 ≤ escape f := integral_nonneg hf.nonneg

theorem coord_nn (hf : IsLaw f) (i : Fin n) : 0 ≤ coordEscape f i := integral_nonneg hf.nonneg

theorem coord_le (hf : IsLaw f) (i : Fin n) : coordEscape f i ≤ escape f :=
  setIntegral_mono_set hf.integrable.integrableOn (Eventually.of_forall hf.nonneg)
    (Eventually.of_forall (tail_out i))

def total (f : Density n) := ∑ i, coordEscape f i
def count (x : V n) : ℝ := ∑ i, (tail i).indicator (fun _ => (1 : ℝ)) x
def Joint (f : Density n) (L : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (∫ x in tail i ∩ tail j, f x) ≤ L * coordEscape f i * coordEscape f j

theorem count_mul (g : Density n) (x : V n) :
    count x * g x = ∑ i, (tail i).indicator g x := by
  unfold count
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ tail i <;> simp [h]

theorem count_int {g : Density n} (hg : Integrable g) :
    Integrable (fun x => count x * g x) := by
  simp_rw [count_mul]
  exact integrable_finsetSum _ fun i _ => hg.indicator (measurableTail i)

theorem count_sum {g : Density n} (hg : Integrable g) :
    (∫ x, count x * g x) = ∑ i, ∫ x in tail i, g x := by
  simp_rw [count_mul]
  rw [integral_finsetSum _ fun i _ => hg.indicator (measurableTail i)]
  simp_rw [integral_indicator (measurableTail _)]

theorem second_count (hf : IsLaw f) {L : ℝ} (hL : 0 ≤ L) (hj : Joint f L) :
    (∫ x, count x * (count x * f x)) ≤ (1 + L * total f) * total f := by
  rw [count_sum (count_int hf.integrable)]
  unfold total
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [count_mul]
  rw [integral_finsetSum _ (fun j _ => (hf.integrable.indicator (measurableTail j)).integrableOn),
    add_mul, one_mul]
  have diag : coordEscape f i = ∑ j : Fin n, if j = i then coordEscape f i else 0 := by simp
  conv_rhs => lhs; rw [diag]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_indicator (measurableTail j), Measure.restrict_restrict (measurableTail j)]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, inter_self]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hL (coord_nn hf i)) (coord_nn hf i))
  simp only [Ne.symm h, ↓reduceIte, zero_add]
  exact hj j i (Ne.symm h)

/-- Cauchy on the exceedance count in dual form, tested at 1 + L S.
There is no division by ε or by S, so the zero-tail case is included. -/
theorem sum_bound (hf : IsLaw f) {L : ℝ} (hL : 0 ≤ L) (hj : Joint f L)
    (hsmall : L * escape f ≤ 1 / 2) : total f ≤ 2 * escape f := by
  let t := 1 + L * total f
  have hs : 0 ≤ total f := Finset.sum_nonneg fun i _ => coord_nn hf i
  have ht : 0 < t := by unfold t; positivity
  have h := integral_mono ((count_int hf.integrable).const_mul (2 * t))
    ((count_int (count_int hf.integrable)).add
      ((hf.integrable.indicator (closedQ n).measurableSet.compl).const_mul (t ^ 2)))
    (by
      intro x
      change 2 * t * (count x * f x) ≤ count x * (count x * f x) +
        t ^ 2 * (Q n)ᶜ.indicator f x
      by_cases hx : x ∈ Q n
      · have hz : count x = 0 := Finset.sum_eq_zero fun i _ =>
          indicator_of_notMem (fun h => tail_out i h hx) _
        simp [hx, hz]
      rw [indicator_of_mem (mem_compl hx)]
      nlinarith only [mul_nonneg (sq_nonneg (count x - t)) (hf.nonneg x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, count_sum hf.integrable,
    integral_add (count_int (count_int hf.integrable))
      ((hf.integrable.indicator (closedQ n).measurableSet.compl).const_mul (t ^ 2)),
    integral_const_mul, integral_indicator (closedQ n).measurableSet.compl] at h
  change 2 * t * total f ≤ _ + t ^ 2 * escape f at h
  have h2 : (∫ x, count x * (count x * f x)) ≤ t * total f := second_count hf hL hj
  have h3 : total f ≤ t * escape f := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [h, h2]
  unfold t at h3
  nlinarith only [h3, mul_le_mul_of_nonneg_right hsmall hs]
end Escape
end Diagonal
