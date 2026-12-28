-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.QuadraticMGFCut
public import Diagonal.MatchFibers

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Diagonal.Match.QuadraticMGF

variable {n : ℕ}

/-- Polarize the partition identity in MatchEstimates. Each entry can have
either sign, and no relation between opposite entries is required. -/
theorem signed_partition (F : Fin n → Fin n → ℝ) :
    (∑ _s : Fin n → Bool, ∑ i, ∑ j, F i j) =
      ∑ s : Fin n → Bool, ((∑ i, F i i) +
        4 * ∑ i, ∑ j, if s i = false ∧ s j = true then F i j else 0) := by
  let U : Mat n := Matrix.of fun i j => (F i j + 1) / 2
  let W : Mat n := Matrix.of fun i j => (F i j - 1) / 2
  have hdiff (i j) : U i j ^ 2 - W i j ^ 2 = F i j := by
    simp only [U, W, Matrix.of_apply]
    ring
  have hcut (s : Fin n → Bool) (i j) :
      (if s i = false ∧ s j = true then U i j ^ 2 else 0) -
      (if s i = false ∧ s j = true then W i j ^ 2 else 0) =
      if s i = false ∧ s j = true then F i j else 0 := by
    split <;> simp [hdiff]
  have h := congrArg₂ (fun a b : ℝ => a - b) (partition_sum U) (partition_sum W)
  simp only [frob_sq, block, ← Finset.sum_sub_distrib, add_sub_add_comm,
    ← mul_sub, hcut, hdiff] at h
  exact h

def scoreAt (A : Mat n) (x : V n) :=
  ∑ i, ∑ j, A i j * (3 * (x i * x j) - (1 : Mat n) i j)

theorem score_cont (A : Mat n) : Continuous (scoreAt A) := by
  unfold scoreAt
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop

theorem score_partition (A : Mat n) (x : V n) :
    (∑ _s : Fin n → Bool, scoreAt A x) =
      ∑ s : Fin n → Bool, (diag A x + 12 * cross (cut s A) x) := by
  let F := fun i j => A i j * (3 * (x i * x j) - (1 : Mat n) i j)
  have hd : (∑ i, F i i) = diag A x := by simp [F, diag, Matrix.one_apply]
  have hc (s : Fin n → Bool) :
      (∑ i, ∑ j, if s i = false ∧ s j = true then F i j else 0) =
        3 * cross (cut s A) x := by
    unfold cross vector lin
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : s i = false ∧ s j = true
    · have hne : i ≠ j := by
        intro h
        have hh := hij.1
        rw [h, hij.2] at hh
        contradiction
      simp only [F, cut, Matrix.of_apply, Matrix.one_apply, ite_eq_left hij, ite_eq_right hne]
      ring
    · simp [cut, hij]
  change (∑ _s : Fin n → Bool, ∑ i, ∑ j, F i j) = _
  rw [signed_partition]
  apply Finset.sum_congr rfl
  intro s _
  rw [hd, hc]
  ring

/-- Convex combinations of two tests with the same moment bound. -/
theorem blend (f g : Density n) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : Continuous f) (hg : Continuous g)
    (hf' : (∫ x, Real.exp (f x) * cube n x) ≤ 2)
    (hg' : (∫ x, Real.exp (g x) * cube n x) ≤ 2) :
    (∫ x, Real.exp (t * f x + (1 - t) * g x) * cube n x) ≤ 2 := by
  let w := fun b : Bool => if b then t else 1 - t
  let p := fun b : Bool => if b then f else g
  refine mixture w p (fun x => t * f x + (1 - t) * g x) ?_ ?_ ?_ ?_ ?_ ?_
  · intro b
    cases b <;> simp [w, ht, ht']
  · simp [w]
  · intro b
    cases b <;> simp [p, hf, hg]
  · exact (continuous_const.mul hf).add (continuous_const.mul hg)
  · intro x
    simp [w, p]
  · intro b
    cases b
    · exact hg'
    · exact hf'

/-- For each cut the exponent at denominator 48 is the midpoint of
the diagonal exponent at 24 and the directed cut exponent at 2. -/
theorem score_mgf {A : Mat n} (ha : frob A = 1) :
    (∫ x, Real.exp (scoreAt A x / 48) * cube n x) ≤ 2 := by
  let w := fun _ : Fin n → Bool => (Fintype.card (Fin n → Bool) : ℝ)⁻¹
  let p := fun (s : Fin n → Bool) x => (diag A x + 12 * cross (cut s A) x) / 48
  have hn : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := by positivity
  refine mixture w p (fun x => scoreAt A x / 48) (fun _ => by unfold w; positivity)
    ?_ ?_ ((score_cont _).div_const _) ?_ ?_
  · unfold w
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  · intro s
    unfold p
    exact ((diag_cont A).add (continuous_const.mul (cross_cont _))).div_const _
  · intro x
    unfold p w
    rw [← Finset.mul_sum, ← Finset.sum_div, ← score_partition, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, mul_div_assoc, inv_mul_cancel_left₀ hn]
  · intro s
    have he (x : V n) : p s x =
        1/2 * (diag A x / 24) + (1 - 1/2) * (cross (cut s A) x / 2) := by
      unfold p
      ring
    simp_rw [he]
    exact blend _ _ (1/2) (by norm_num) (by norm_num)
      ((diag_cont A).div_const 24) ((cross_cont _).div_const 2) (diag_mgf ha) (cut_mgf ha s)

/-- Interpolate with the constant zero test to cover larger denominators. -/
theorem score_mgf_scaled {A : Mat n} (ha : frob A = 1) {C : ℝ} (hC : 96 ≤ C) :
    (∫ x, Real.exp (scoreAt A x / (C/2)) * cube n x) ≤ 2 := by
  have hpos : 0 < C := by linarith
  have h0 : (∫ x : V n, Real.exp 0 * cube n x) ≤ 2 := by
    rw [Real.exp_zero, integral_const_mul, (cube_isLaw n).mass]
    norm_num
  have ht := blend (fun x => scoreAt A x / 48) (fun _ => 0) (96/C)
    (by positivity) ((div_le_one hpos).mpr hC) ((score_cont A).div_const _)
    continuous_const (score_mgf ha) h0
  have he (x : V n) :
      96 / C * (scoreAt A x / 48) + (1 - 96 / C) * 0 = scoreAt A x / (C/2) := by
    field_simp
    ring
  simpa only [he] using ht

/-- Passing to the initial block of an enlarged cube leaves the law unchanged. -/
theorem cylinder (A : Mat n) (k : ℕ) (C : ℝ) :
    (∫ y in Q (n+k), Real.exp (quadratic A k y / (C/2))) * ((2 : ℝ)^(n+k))⁻¹ =
      ∫ x, Real.exp (scoreAt A x / (C/2)) * cube n x := by
  rw [← cube_avg, Potential.split_integral (n := n) (k := k)
    (cube_product_int ((quadratic_continuous A k).div_const (C/2)).rexp)]
  have he (x : V n) (y : V k) :
      quadratic A k (Potential.joinV n k (x,y)) = scoreAt A x := by
    simp only [quadratic, Potential.join_left, scoreAt]
  simp_rw [he, integral_const_mul, Potential.cube_marginal]

end Diagonal.Match.QuadraticMGF

namespace Diagonal.Match

/-- A dimension-free exponential moment for the centered quadratic score
on any initial block of the cube. The test matrix need not be symmetric. -/
theorem cubeMoment_of_le {C : ℝ} (hC : 96 ≤ C) : CubeMoment C := by
  refine ⟨by linarith, ?_⟩
  intro n k _ A ha
  rw [QuadraticMGF.cylinder]
  exact QuadraticMGF.score_mgf_scaled ha hC

theorem cubeMoment_96 : CubeMoment 96 := cubeMoment_of_le le_rfl

end Diagonal.Match
