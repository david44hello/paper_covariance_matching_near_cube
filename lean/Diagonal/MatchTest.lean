-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchCombine
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

variable {S : Set (V n)}

/-- The analytic input for a compact test on a near-full convex restriction.
Only the operator bound and the two types of marginal error are needed. -/
def TestBound (C : ℝ) : Prop :=
  ∀ {m : ℕ} (S : Set (V m)), S ⊆ Q m → IsClosed S → Convex ℝ S →
    let M := Q m \ S
    let a := fraction M
    let R := (score M).trace + (C+1) * a
    a ≤ R → C * R < 6 →
    ∃ (h : ℝ → ℝ) (B : ℝ), Continuous h ∧ 0 < B ∧
      (∀ v : V m, avg M (fun x => (∑ i, v i * h (x i)) ^ 2) ≤
        (C/36) * R * ∑ i, v i ^ 2) ∧
      (∀ i, |avg M (fun x => x i) - avg M (fun x => h (x i))| ≤ B * a) ∧
      B * (∑ i, |avg M (fun x => x i) - avg M (fun x => h (x i))|) ≤ C/36 * R

theorem test_CS (hs : S ⊆ Q n) {h : ℝ → ℝ} (hh : Continuous h) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ v : V n, avg S (fun x => (∑ i, v i * h (x i)) ^ 2) ≤ B * ∑ i, v i ^ 2) :
    (∑ i, (avg S (fun x => h (x i)))^2) ≤ fraction S * B := by
  let v := fun i => avg S (fun x => h (x i))
  let u := fun x : V n => ∑ i, v i * h (x i)
  have hu (i) : Continuous (fun x : V n => v i * h (x i)) :=
    continuous_const.mul (hh.comp (continuous_apply i))
  have hc : Continuous u := continuous_finsetSum _ (fun i _ => hu i)
  have h1 : avg S u = ∑ i, v i ^ 2 := by
    unfold u
    rw [avg_sum hs hu]
    exact Finset.sum_congr rfl fun i _ => by rw [avg_mul, sq]
  have h2 : avg S (fun x => u x ^ 2) ≤ B * ∑ i, v i ^ 2 := ht v
  have ha : 0 ≤ fraction S := by unfold fraction; positivity
  have hi : IntegrableOn (fun _ => (1:ℝ)) S := int_c hs continuous_const
  have h3 := Escape.weighted_sq hi (fun _ => zero_le_one) (u := u)
    (by simpa [IntegrableOn] using int_c hs hc)
    (by simpa [IntegrableOn, Pi.pow_def] using int_c hs (hc.pow 2))
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h3
  have h4 : avg S u ^ 2 ≤ fraction S * avg S (fun x => u x ^ 2) := by
    unfold avg fraction
    rw [mul_pow, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  rw [h1] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h2 ha)
  rcases (show 0 ≤ ∑ i, v i ^ 2 by positivity).eq_or_lt with hz|hz
  · exact hz.ge.trans (mul_nonneg ha hb)
  exact le_of_mul_le_mul_right (by rw [← sq, mul_assoc]; exact h5) hz

theorem test_error {v w : V n} {a C R B : ℝ} (ha : 0 ≤ a)
    (hv : (∑ i, v i ^ 2) ≤ a * (C/36 * R))
    (h1 : ∀ i, |w i - v i| ≤ B * a) (h2 : B * (∑ i, |w i - v i|) ≤ C/36 * R) :
    9 * (∑ i, w i ^ 2) ≤ C * a * R := by
  have h : (∑ i, w i ^ 2) ≤ ∑ i, (2 * v i ^ 2 + (2*B) * a * |w i - v i|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have ht := mul_le_mul_of_nonneg_right (h1 i) (abs_nonneg (w i - v i))
    rw [← sq, sq_abs] at ht
    nlinarith [sq_nonneg (w i - 2 * v i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith only [h, hv, mul_le_mul_of_nonneg_left h2 ha]

theorem mean_near {C : ℝ} (hC : 0 < C) (ht : TestBound C)
    {S : Set (V n)} (hs : S ⊆ Q n) (hc : IsClosed S) (hv : Convex ℝ S)
    (hr : fraction (Q n \ S) ≤ (score (Q n \ S)).trace + (C+1)*fraction (Q n \ S)) :
    9 * (∑ i, (avg (Q n \ S) (fun x => x i))^2) ≤
      C * fraction (Q n \ S) * ((score (Q n \ S)).trace + (C+1)*fraction (Q n \ S)) := by
  let M := Q n \ S
  let R := (score M).trace + (C+1)*fraction M
  have ha : 0 ≤ fraction M := by unfold fraction; positivity
  have hr' : 0 ≤ R := ha.trans hr
  rcases lt_or_ge (C * R) 6 with h|h
  · obtain ⟨g, B, hg, _, hop, h1, h2⟩ := ht S hs hc hv hr h
    exact test_error ha (test_CS sdiff_subset hg (by positivity) hop) h1 h2
  · have hm : MeasurableSet M := (Q_body n).1.measurableSet.diff hc.measurableSet
    have hb := Retained.mean_mass M hm
    have he (i : Fin n) : Escape.moment (cube n) M i = avg M (fun x => x i) := by
      unfold Escape.moment avg
      rw [← integral_mul_const]
      refine setIntegral_congr_fun hm fun x hx => ?_
      rw [cube_eq_on hx.1]
    unfold Escape.len2 at hb
    rw [Retained.cube_mass (S := M) sdiff_subset hm] at hb
    simp_rw [he] at hb
    change 9 * (∑ i, avg M (fun x => x i) ^ 2) ≤ C * fraction M * R
    nlinarith only [mul_le_mul_of_nonneg_right h ha, hb, sq_nonneg (fraction M)]

/-- From the projected scalar inequality and the two small-defect test estimates
to the section mean estimate, including null retained sets. -/
theorem section_mean_from_test {C : ℝ} (hC : 2 ≤ C) (hs : Escape.ScalarInput)
    (ht : TestBound C) : MeanBound C := by
  intro m S hS hc hv
  let M := Q m \ S
  have ha : 0 ≤ fraction M := by unfold fraction; positivity
  have hn : (∑ i, max 0 (-score M i i)) ≤ C * fraction M := by
    by_cases hp : 0 < volume S
    · have hbody : Body S := ⟨(Q_body m).1.of_isClosed_subset hc hS,
        hv, (hv.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hp⟩
      exact Retained.negative_parts hC hs S hbody
    have hz : volume S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hp)
    have he : score M = 0 := by
      have hq : score (Q m) = 0 := by rw [score_diff (Q_body m), sub_self]
      rw [← hq]
      ext i j
      let g := fun x : V m => (3 * (x i * x j) - (1 : Mat m) i j) * ((2 : ℝ)^m)⁻¹
      have hi := int_c (Subset.refl (Q m)) (show Continuous g by unfold g; fun_prop)
      change (∫ x in Q m \ S, g x) = ∫ x in Q m, g x
      rw [setIntegral_sdiff hc.measurableSet hi hS, Measure.restrict_eq_zero.mpr hz,
        integral_zero_measure, sub_zero]
    simp only [he, Matrix.zero_apply, neg_zero, max_self, Finset.sum_const_zero]
    exact mul_nonneg (by linarith) ha
  have hh : fraction M ≤ (score M).trace + (C+1)*fraction M := by
    have h : (∑ i, -score M i i) ≤ C * fraction M :=
      (Finset.sum_le_sum (fun i _ => le_max_right 0 (-score M i i))).trans hn
    rw [Finset.sum_neg_distrib] at h
    change -(score M).trace ≤ _ at h
    linarith
  exact ⟨hh, mean_near (by linarith : 0 < C) ht hS hc hv hh⟩

end Match
end Diagonal

