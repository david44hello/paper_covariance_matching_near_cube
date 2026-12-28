-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CompressionGram
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Compression
open Envelope Matrix
open scoped Matrix.Norms.Frobenius
variable {n r k : ℕ} {ε : ℝ}

abbrev E (r : ℕ) := EuclideanSpace ℝ (Fin r)

def scaled (X : Factor n r) (i : Fin n) : E r :=
  WithLp.toLp 2 fun j => Real.sqrt n * X i j

theorem scaled_sq (X : Factor n r) (i : Fin n) :
    ‖scaled X i‖^2 = (n:ℝ) * ∑ j, X i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Real.sqrt n * X i j)^2 = _
  rw [mul_pow,Real.sq_sqrt (by positivity)]

theorem scaled_dist (X : Factor n r) (i j : Fin n) :
    dist (scaled X i) (scaled X j) ^ 2 = (n:ℝ) * ∑ u, (X i u - X j u)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (Real.sqrt n * X i u - Real.sqrt n * X j u)^2 = _
  rw [← mul_sub,mul_pow,Real.sq_sqrt (by positivity)]

/-- A finite coloring of the scaled rows, valid in every ambient dimension. -/
theorem colors (r : ℕ) (hp : 0 < ε) :
    ∃ (k : ℕ) (c : E r → Fin k), ∀ x y, ‖x‖ ≤ ε⁻¹ → ‖y‖ ≤ ε⁻¹ →
      c x = c y → dist x y ≤ ε := by
  classical
  let K := Metric.closedBall (0 : E r) ε⁻¹
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨t,hcov⟩ := hk.elim_finite_subcover (fun x : E r => Metric.ball x (ε/2))
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos hp)⟩)
  have h (x : E r) (hx : ‖x‖ ≤ ε⁻¹) : ∃ u : t, dist x u.val < ε/2 := by
    have hm : x ∈ K := by simpa [K] using hx
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hcov hm)
    obtain ⟨h',hu⟩ := mem_iUnion.mp hu
    exact ⟨⟨u,h'⟩,hu⟩
  obtain ⟨u,_⟩ := h 0 (by simp [hp.le])
  let a (x : E r) := if hx : ‖x‖ ≤ ε⁻¹ then (h x hx).choose else u
  have ha (x) (hx : ‖x‖ ≤ ε⁻¹) : dist x (a x).val < ε/2 := by
    rw [show a x = (h x hx).choose from dite_eq_left hx]
    exact (h x hx).choose_spec
  refine ⟨_,fun x => Fintype.equivFin t (a x),fun x y hx hy he => ?_⟩
  have he' := (Fintype.equivFin t).injective he
  have h₁ := ha x hx
  rw [he'] at h₁
  exact (dist_triangle_right x y (a y).val).trans (by linarith [ha y hy])

def light (X : Factor n r) (ε : ℝ) :=
  Finset.univ.filter fun i => ‖scaled X i‖ ≤ ε⁻¹

theorem light_card {X : Factor n r} (hx : ‖X‖ ≤ 1) (hp : 0 < ε) :
    (1 - ε^2) * n ≤ ((light X ε).card : ℝ) := by
  have h (i : Fin n) : (1:ℝ) ≤ (if i ∈ light X ε then 1 else 0) + ε^2 * ‖scaled X i‖^2 := by
    by_cases hi : i ∈ light X ε
    · rw [ite_eq_left hi]; exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right hi,zero_add,← mul_pow]
    have h' : ε⁻¹ < ‖scaled X i‖ := lt_of_not_ge fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact one_le_pow₀ ((inv_lt_iff_one_lt_mul₀' hp).mp h').le
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Finset.filter_mem_eq_inter,Finset.univ_inter,scaled_sq,← Finset.mul_sum,← norm_sq] at hh
  have hn : ‖X‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith only [hh,mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε^2 * (n:ℝ))]

def split (s : Finset (Fin n)) (c : Fin n → Fin k) : Blocks n k where
  J a := s.filter fun i => c i = a
  disjoint := by
    intro a b hab
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      hab ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

theorem split_total (s : Finset (Fin n)) (c : Fin n → Fin k) :
    (∑ a, (split s c).propn a) = (s.card:ℝ) / n := by
  simp only [Blocks.propn,split,← Finset.sum_div,← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter,Finset.mem_univ,Finset.filter_true]

def Close (B : Blocks n k) (X : Factor n r) (ε : ℝ) : Prop :=
  ∀ a i j, i ∈ B.J a → j ∈ B.J a → ∑ u, (X i u - X j u)^2 ≤ ε^2 / n

theorem partition (r : ℕ) (hp : 0 < ε) :
    ∃ k : ℕ, ∀ {n : ℕ}, 0 < n → ∀ X : Factor n r, ‖X‖ ≤ 1 →
      ∃ B : Blocks n k, Close B X ε ∧ 1 - ε^2 ≤ ∑ a, B.propn a ∧ ∑ a, B.propn a ≤ 1 := by
  obtain ⟨k,c,hc⟩ := colors r hp
  refine ⟨k,?_⟩
  intro n hn X hx
  have hn' : 0 < (n:ℝ) := by positivity
  let s := light X ε
  refine ⟨split s (c ∘ scaled X),?_,?_,?_⟩
  · intro a i j hi hj
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have h := hc (scaled X i) (scaled X j) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 (hi'.trans hj'.symm)
    have h' := pow_le_pow_left₀ dist_nonneg h 2
    rw [scaled_dist,mul_comm] at h'
    exact (le_div_iff₀ hn').mpr h'
  · rw [split_total,le_div_iff₀ hn']
    exact light_card hx hp
  rw [split_total,div_le_iff₀ hn',one_mul]
  exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)

end Diagonal.Compression
