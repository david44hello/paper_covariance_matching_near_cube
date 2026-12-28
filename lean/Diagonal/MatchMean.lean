-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchSections
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

/-- Equation (sectionmean) on a closed convex subset of the cube,
with a factor of 9 absorbed into the absolute constant. -/
def MeanBound (C : ℝ) : Prop := ∀ {m : ℕ} (S : Set (V m)), S ⊆ Q m →
    IsClosed S → Convex ℝ S →
    let M := Q m \ S
    let a := fraction M
    let R := (score M).trace + (C+1) * a
    a ≤ R ∧ 9 * (∑ i, (avg M (fun x => x i))^2) ≤ C * a * R

theorem cylinder_zero {K : Set (V n)} (hK : IsClosed K) {s : Fin n → Bool}
    (hc : ∀ x y, mix s x y ∈ K ↔ y ∈ K) {i : Fin n} (hi : s i = true) :
    score (Q n \ K) i i = 0 := by
  let t := fun i => !(s i)
  let g := fun x : V n => (3 * (x i * x i) - (1 : Mat n) i i) * ((2 : ℝ)^n)⁻¹
  have hg : Continuous g := by unfold g; fun_prop
  have hq : score (Q n) = 0 := by rw [score_diff (Q_body n), sub_self]
  have hz : (∫ y in Q n, g y) = 0 := congrArg (fun A : Mat n => A i i) hq
  have he (x y) : mix t x y = mix s y x := by
    ext j
    cases h : s j <;> simp [mix,t,h]
  have hv (x y) : g (mix t x y) = g y := by simp [g, mix, t, hi]
  have hm (x) : (∫ y in Q n \ (mix t x ⁻¹' K), g (mix t x y)) = 0 := by
    simp_rw [hv x]
    by_cases hx : x ∈ K
    · have hu : mix t x ⁻¹' K = univ := by ext y; simp [he, hc, hx]
      simp [hu]
    · have hu : mix t x ⁻¹' K = ∅ := by ext y; simp [he, hc, hx]
      simpa [hu] using hz
  have hl := by_sections hK t hg (fun x => (hm x).ge)
  have hu := by_sections hK t hg.neg (fun x => by simp only [Pi.neg_apply, integral_neg, hm, neg_zero, le_refl])
  change 0 ≤ ∫ x in Q n \ K, -(g x) at hu
  rw [integral_neg] at hu
  exact le_antisymm (neg_nonneg.mp hu) hl

theorem trace_cylinder {K : Set (V n)} (hK : IsClosed K) {s : Fin n → Bool}
    (hc : ∀ x y, mix s x y ∈ K ↔ y ∈ K) :
    (∑ i, if s i = false then score (Q n \ K) i i else 0) =
      (score (Q n \ K)).trace := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  cases hi : s i
  · rfl
  · exact (cylinder_zero hK hc hi).symm

theorem centroid_young {m v : V n} {a C R : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hr : a ≤ R) (hm : 9 * (∑ i, m i ^ 2) ≤ C * a * R) :
    2 * (∑ i, 3 * v i * m i) ≤ C * R + (∑ i, 3 * v i ^ 2) * a := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v m
  have ht : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have hu := mul_le_mul_of_nonneg_left hm ht
  simp_rw [mul_assoc (3:ℝ), ← Finset.mul_sum]
  have hp := ha.trans hr
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hh, hu, sq_nonneg (C*R - 3 * (∑ i, v i ^ 2) * a)]

theorem mean_to_test {C : ℝ} (hC : 0 ≤ C) (hm : MeanBound C) : SectionMean C := by
  intro n K hK hc s hcy v _
  let M := Q n \ K
  have hs : M ⊆ Q n := sdiff_subset
  have h := hm (Q n ∩ K) inter_subset_left ((Q_body n).1.isClosed.inter hK)
    ((Q_body n).2.1.inter hc)
  have he : Q n \ (Q n ∩ K) = M := by unfold M; ext; simp
  dsimp only at h
  rw [he] at h
  have ha : 0 ≤ fraction M := by unfold fraction; positivity
  have hy := centroid_young (v := v) ha hC h.1 h.2
  let D := fun y => (∑ i, diagTerm s i y) + (C+1)
  let c := ∑ i, 3 * v i ^ 2
  let b := fun y : V n => ∑ i, 3 * (v i * y i)
  have hd : IntegrableOn D M := int_c hs
    ((continuous_finsetSum _ (fun i _ => diag_cont s i)).add continuous_const)
  have hb (i) : Continuous (fun y : V n => 3 * (v i * y i)) := by fun_prop
  have hbi : IntegrableOn b M := int_c hs (continuous_finsetSum _ (fun i _ => hb i))
  have hconst : IntegrableOn (fun _ => c) M := int_c hs continuous_const
  have hsum : IntegrableOn (fun y => C * D y + c) M := (hd.const_mul _).add hconst
  have hb' : avg M b = ∑ i, 3 * v i * avg M (fun y => y i) := by
    unfold b
    rw [avg_sum hs hb]
    exact Finset.sum_congr rfl fun i _ => by rw [avg_mul, avg_mul, mul_assoc]
  have hd' : avg M D = (score M).trace + (C+1) * fraction M := by
    unfold D
    rw [avg_diag hs, trace_cylinder hK hcy]
  rw [← hb', ← hd'] at hy
  change 0 ≤ ∫ y in M, C * D y + c - 2 * b y
  rw [integral_sub hsum (hbi.const_mul _), integral_add (hd.const_mul _) hconst,
    setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul]
  change 2 * avg M b ≤ C * avg M D + c * fraction M at hy
  unfold avg fraction at hy
  apply nonneg_of_mul_nonneg_left _ (show 0 < ((2:ℝ)^n)⁻¹ by positivity)
  linarith only [hy]

end Match
end Diagonal

