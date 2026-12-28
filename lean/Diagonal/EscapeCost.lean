-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeMoments
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! The signed first-exit estimates and their summation. -/

/-- Integrated directional second moments on an unrestricted coordinate tail.
Only a two-dimensional marginal is involved. -/
def Directional (f : Density n) (L : ℝ) : Prop :=
  ∀ i : Fin n, ∀ v : V n,
    (∫ x in tail i, proj v x ^ 2 * f x) ≤ L * coordEscape f i * len2 v

theorem tail_sq {L : ℝ} (hd : Directional f L) (i : Fin n) :
    sqMom f (tail i) i ≤ L * coordEscape f i := by
  simpa [proj, len2, sqMom, Pi.single_apply] using hd i (Pi.single i 1)

theorem event_mean (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {s : Set (V n)} {B : ℝ}
    (hb : ∀ v, (∫ x in s, proj v x ^ 2 * f x) ≤ B * len2 v)
    (hB : 0 ≤ B) :
    len2 (moment f s) ≤ mass f s * B := by
  let m := moment f s
  have h := weighted_sq (hf.integrable.integrableOn (s := s)) hf.nonneg
    (int_proj hf hc hv m).integrableOn (int_proj_sq hf hc hv m).integrableOn
  rw [proj_moment hf hc hv] at h
  have he : proj m (moment f s) = len2 m := by simp only [proj, len2, pow_two, m]
  rw [he] at h
  rcases (len2_nn m).eq_or_lt with hz | hz
  · exact hz.symm.le.trans (mul_nonneg (mass_nn hf s) hB)
  apply le_of_mul_le_mul_right _ hz
  rw [mul_assoc]
  exact (show len2 m * len2 m ≤ _ from (pow_two _).symm.le.trans h).trans
    (mul_le_mul_of_nonneg_left (hb m) (mass_nn hf s))

theorem face_proj (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hd : Directional f L) (a : Fin n × Bool) (v : V n) :
    (∫ x in face a, proj v x ^ 2 * f x) ≤ L * coordEscape f a.1 * len2 v :=
  (setIntegral_mono_set (int_proj_sq hf hc hv v).integrableOn
    (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x))
    (Eventually.of_forall (face_tail a))).trans (hd _ _)

theorem outside_mean (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 0 ≤ L) (hd : Directional f L)
    (hs : total f ≤ 2 * escape f) :
    len2 (moment f (Q n)ᶜ) ≤ 4 * L * escape f ^ 2 := by
  have he := escape_nn hf
  have h := event_mean hf hc hv (s := (Q n)ᶜ) (B := 4 * L * escape f)
    (by
      intro v
      rw [← sum_faces _ (int_proj_sq hf hc hv v)]
      refine (Finset.sum_le_sum (s := Finset.univ) fun a _ => face_proj hf hc hv hd a v).trans ?_
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← Finset.sum_mul, ← Finset.mul_sum]
      change (L + L) * total f * len2 v ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hL) (len2_nn v)])
    (by positivity)
  change _ ≤ escape f * _ at h
  exact h.trans_eq (by ring)

theorem face_cost (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 0 ≤ L) (hd : Directional f L) (hi : IntervalScalar f)
    (a : Fin n × Bool) :
    cost f (face a) ≤ 6 * L * coordEscape f a.1 +
      12 * ∑ j, sqMom f (tail j ∩ face a) j := by
  rcases (mass_nn hf (face a)).eq_or_lt with hz | hp
  · have hz' : f =ᵐ[volume.restrict (face a)] 0 :=
      (integral_eq_zero_iff_of_nonneg hf.nonneg hf.integrable.integrableOn).mp hz.symm
    have ht (j : Fin n) : sqMom f (face a) j = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz'] with x hx; simp [hx]
    simp only [cost, ht, ← hz, mul_zero, sub_self, Finset.sum_const_zero]
    exact add_nonneg (mul_nonneg (by positivity) (coord_nn hf _)) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
        mul_nonneg (sq_nonneg _) (hf.nonneg x)))
  have hm := event_mean hf hc hv (face_proj hf hc hv hd a)
    (mul_nonneg hL (coord_nn hf _))
  apply le_of_mul_le_mul_left _ hp
  unfold cost
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => scalar hf hc hv hi (measurableFace a) (convexFace a) j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold len2 at hm
  linarith only [hm]

/-- The transverse tail budget occurs only once across all faces. -/
theorem sum_face_tails (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hd : Directional f L) :
    (∑ a : Fin n × Bool, ∑ j, sqMom f (tail j ∩ face a) j) ≤ L * total f := by
  rw [Finset.sum_comm, total, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let u : Density n := fun x => x j ^ 2 * f x
  have hu : Integrable u := int_sq hc hv j
  have h := sum_faces _ (hu.indicator (measurableTail j))
  simp_rw [integral_indicator (measurableTail j), Measure.restrict_restrict (measurableTail j)] at h
  refine h.le.trans ?_
  exact (setIntegral_mono_set hu.integrableOn (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (hf.nonneg x)) (Eventually.of_forall inter_subset_left)).trans
    (tail_sq hd j)

theorem sum_face_cost (hc : Centered f) (hv : UnitVar f) (hf : IsLaw f) :
    (∑ a : Fin n × Bool, cost f (face a)) = cost f (Q n)ᶜ := by
  unfold cost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold sqMom mass
  rw [sum_faces _ (int_sq hc hv j), sum_faces f hf.integrable]

theorem outside_cost (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {L : ℝ} (hL : 0 ≤ L) (hd : Directional f L) (hi : IntervalScalar f)
    (hs : total f ≤ 2 * escape f) :
    cost f (Q n)ᶜ ≤ 48 * L * escape f := by
  rw [← sum_face_cost hc hv hf]
  refine (Finset.sum_le_sum fun a _ => face_cost hf hc hv hL hd hi a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  unfold total at hs
  have ht := sum_face_tails hf hc hv hd
  unfold total at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hs hL]

end Escape
end Diagonal
