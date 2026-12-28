-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchBody
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

variable {k : ℕ}

/-- The centered quadratic score on the first n coordinates. -/
def quadratic (A : Mat n) (k : ℕ) (y : V (n+k)) :=
  ∑ i, ∑ j, A i j * (3 * (y (Fin.castAdd k i) * y (Fin.castAdd k j)) - (1 : Mat n) i j)

theorem quadratic_continuous (A : Mat n) (k : ℕ) : Continuous (quadratic A k) := by
  unfold quadratic
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop

theorem quadratic_bound {A : Mat n} (ha : frob A = 1) {y : V (n+k)}
    (hy : y ∈ Q (n+k)) : quadratic A k y ≤ 4 * n := by
  have h1 : (∑ i, ∑ j, |A i j|) ≤ n := by
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin n × Fin n => |A p.1 p.2|)
    simp only [Finset.card_univ, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, sq_abs, ← frob_sq, ha] at hc
    exact le_of_sq_le_sq (by simpa [sq] using hc) (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
  unfold quadratic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  have hy' := mul_le_mul (hy (Fin.castAdd k i)) (hy (Fin.castAdd k j))
    (abs_nonneg _) zero_le_one
  have hI : |(1 : Mat n) i j| ≤ 1 := by simp [Matrix.one_apply]; split <;> norm_num
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem score_pairing {S : Set (V (n+k))} (hS : S ⊆ Q (n+k)) (A : Mat n) :
    (∫ y in S, quadratic A k y) * ((2 : ℝ)^(n+k))⁻¹ =
    ∑ i, ∑ j, A i j * topBlock (n := n) (score S) i j := by
  let q (i j : Fin n) (y : V (n+k)) :=
    3 * (y (Fin.castAdd k i) * y (Fin.castAdd k j)) - (1 : Mat n) i j
  have hi (i j) : IntegrableOn (fun y => A i j * q i j y) S :=
    ((show Continuous (fun y => A i j * q i j y) by unfold q; fun_prop).continuousOn.integrableOn_compact (Q_body _).1).mono_set hS
  have hi' (i) : IntegrableOn (fun y => ∑ j, A i j * q i j y) S :=
    integrable_finsetSum _ (fun j _ => hi i j)
  unfold quadratic
  rw [integral_finsetSum _ (fun i _ => hi' i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [topBlock, score, Matrix.submatrix_apply, Matrix.of_apply]
  rw [integral_const_mul, integral_mul_const, mul_assoc]
  simp [q, Matrix.one_apply]

theorem score_dual {S : Set (V (n+k))} (hS : S ⊆ Q (n+k))
    (h : 0 < frob (topBlock (n := n) (score S))) :
    ∃ A : Mat n, frob A = 1 ∧ (∫ y in S, quadratic A k y) * ((2 : ℝ)^(n+k))⁻¹ =
      frob (topBlock (n := n) (score S)) := by
  let B := topBlock (n := n) (score S)
  refine ⟨(frob B)⁻¹ • B, ?_, ?_⟩
  · have he : frob ((frob B)⁻¹ • B) ^ 2 = 1 := by
      rw [frob_sq]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← frob_sq]
      rw [inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero 2 h.ne')
    have hh : 0 ≤ frob ((frob B)⁻¹ • B) := Real.sqrt_nonneg _
    nlinarith
  · rw [score_pairing hS]
    change (∑ i, ∑ j, ((frob B)⁻¹ • B) i j * B i j) = frob B
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← sq, ← Finset.mul_sum, ← frob_sq]
    rw [sq, inv_mul_cancel_left₀ h.ne']

theorem missing_fraction {K : Set (V n)} (hK : Body K) (hv : volume.real K = 2^n) :
    volume.real (Q n \ K) * ((2 : ℝ)^n)⁻¹ = tv (uniform K) (cube n) := by
  have hi := integral_inter_add_sdiff (μ := volume) hK.1.measurableSet
    (show IntegrableOn (fun _ => ((2 : ℝ)^n)⁻¹) (Q n) from
      integrableOn_const (Q_body _).1.measure_lt_top.ne)
  have he : (fun x => min (uniform K x) (cube n x)) =
      (Q n ∩ K).indicator (fun _ => ((2 : ℝ)^n)⁻¹) := by
    funext x
    have hx : 0 ≤ ((2 : ℝ)^n)⁻¹ := by positivity
    by_cases hk : x ∈ K <;> by_cases hq : x ∈ Q n <;>
      simp [uniform, cube, hk, hq, hv, volume_Q, hx]
  rw [tv_overlap hK.isLaw (cube_isLaw n), he,
    integral_indicator ((Q_body _).1.measurableSet.inter hK.1.measurableSet)]
  rw [setIntegral_const, setIntegral_const, setIntegral_const, volume_Q,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_inv_cancel₀ (by positivity)] at hi
  rw [setIntegral_const, smul_eq_mul]
  linarith

/-- A single exponential moment for a quadratic test. It is sufficient to
prove this on the cube, with no quantification over convex bodies. -/
def CubeMoment (C : ℝ) : Prop :=
  4 ≤ C ∧ ∀ (n k : ℕ), 1 ≤ n → ∀ A : Mat n, frob A = 1 →
    (∫ y in Q (n+k), Real.exp (quadratic A k y / (C/2))) * ((2 : ℝ)^(n+k))⁻¹ ≤ 2

theorem scalar_cut {t C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    t ≤ (C/2) * (-Real.log x + x * Real.exp (t / (C/2))) := by
  have h := Real.add_one_le_exp (Real.log x + t / (C/2))
  rw [Real.exp_add, Real.exp_log hx] at h
  rw [mul_comm, ← div_le_iff₀ (half_pos hC)]
  linarith

theorem exponential_cut {C x : ℝ} {S : Set (V (n+k))} {A : Mat n}
    (hS : S ⊆ Q (n+k)) (hx : 0 < x)
    (he : volume.real S * ((2 : ℝ)^(n+k))⁻¹ = x) (hC : 0 < C)
    (hM : (∫ y in Q (n+k), Real.exp (quadratic A k y / (C/2))) *
      ((2 : ℝ)^(n+k))⁻¹ ≤ 2) :
    (∫ y in S, quadratic A k y) * ((2 : ℝ)^(n+k))⁻¹ ≤
      C * x * (1 - Real.log x) := by
  let E := fun y => Real.exp (quadratic A k y / (C/2))
  have hi : IntegrableOn E (Q (n+k)) :=
    (Real.continuous_exp.comp ((quadratic_continuous A k).div_const _)).continuousOn.integrableOn_compact
      (Q_body _).1
  have hi' : IntegrableOn (quadratic A k) S :=
    ((quadratic_continuous A k).continuousOn.integrableOn_compact (Q_body _).1).mono_set hS
  have hvol : volume S ≠ ⊤ := ((measure_mono hS).trans_lt (Q_body _).1.measure_lt_top).ne
  have hconst : IntegrableOn (fun _ => -Real.log x) S := integrableOn_const hvol
  have haux : IntegrableOn (fun y => -Real.log x + x * E y) S :=
    hconst.add ((hi.mono_set hS).const_mul x)
  have hu : (∫ y in S, quadratic A k y) ≤ ∫ y in S, (C/2) * (-Real.log x + x * E y) :=
    integral_mono hi' (haux.const_mul _) (fun _ => scalar_cut hC hx)
  rw [integral_const_mul, integral_add hconst ((hi.mono_set hS).const_mul x),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hu
  have ht := setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall fun _ => @hS _)
  have hl : (∫ y in S, E y) * ((2 : ℝ)^(n+k))⁻¹ ≤ 2 :=
    (mul_le_mul_of_nonneg_right ht (by positivity)).trans hM
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((2 : ℝ)^(n+k))⁻¹)).trans ?_
  rw [mul_assoc, add_mul, mul_assoc x, mul_right_comm (volume.real S), he]
  have hlog := Real.log_nonpos hx.le (show x ≤ 1 by
    rw [← he, ← div_eq_mul_inv, div_le_one (by positivity)]
    rw [← volume_Q]
    exact measureReal_mono hS (Q_body _).1.measure_lt_top.ne)
  have h1 := mul_le_mul_of_nonneg_left hl hx.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos hx.le hlog
  convert mul_le_mul_of_nonneg_left
    (show x * -Real.log x + x * ((∫ y in S, E y) * ((2 : ℝ)^(n+k))⁻¹) ≤
      2 * x * (1 - Real.log x) by linarith) (half_pos hC).le using 1
  ring

theorem omitted_from_moment {p : Params} (hM : CubeMoment p.C) : p.Omitted := by
  intro n k hn L hL hv _
  let S := Q (n+k) \ L
  let x := tv (uniform L) (cube (n+k))
  let M := topBlock (n := n) (score S)
  have hx : 0 ≤ x := tv_nonneg _ _
  have hC := p.posC
  have he : volume.real S * ((2 : ℝ)^(n+k))⁻¹ = x := missing_fraction hL hv
  have hs : S ⊆ Q (n+k) := sdiff_subset
  have hsm : MeasurableSet S := (Q_body _).1.measurableSet.diff hL.1.measurableSet
  change frob M ≤ p.C * (n : ℝ) * x ∧
      ∀ s : ℝ, 2 ≤ s → frob M ≤ p.C * s * x * Real.exp (-Real.log x / s)
  by_cases h : 0 < frob M
  swap
  · have hz := le_of_not_gt h
    exact ⟨hz.trans (by positivity), fun s h => hz.trans
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith)) hx) (Real.exp_pos _).le)⟩
  obtain ⟨A, ha, hp⟩ := score_dual hs h
  have hi : IntegrableOn (quadratic A k) S :=
    ((quadratic_continuous A k).continuousOn.integrableOn_compact (Q_body _).1).mono_set hs
  have hb : frob M ≤ p.C * (n : ℝ) * x := by
    have hconst : IntegrableOn (fun _ => 4 * (n : ℝ)) S :=
      integrableOn_const ((measure_mono hs).trans_lt (Q_body _).1.measure_lt_top).ne
    have ht := setIntegral_mono_on hi hconst hsm (fun y hy => quadratic_bound ha (hs hy))
    rw [setIntegral_const, smul_eq_mul] at ht
    rw [← hp]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [mul_comm (volume.real S), mul_assoc, he]
    gcongr
    exact hM.1
  refine ⟨hb, fun s hs' => ?_⟩
  have hx' : 0 < x := hx.lt_of_ne (by intro h0; rw [← h0, mul_zero] at hb; exact h.not_ge hb)
  rw [← hp]
  refine (exponential_cut hs hx' he hC (hM.2 n k hn A ha)).trans ?_
  have hsp : 0 < s := by linarith
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-Real.log x / s)) hsp.le
  rw [mul_add, mul_div_cancel₀ _ hsp.ne', mul_one] at hu
  have ht : 1 - Real.log x ≤ s * Real.exp (-Real.log x / s) := by linarith
  convert mul_le_mul_of_nonneg_left ht (mul_nonneg hC.le hx) using 1
  ring

end Match
end Diagonal

