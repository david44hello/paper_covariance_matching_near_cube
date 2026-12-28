-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingTrim

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)

theorem mat_right (A : Frame n) : mat A * mat A.symm = 1 := by
  unfold mat
  rw [← LinearMap.toMatrix'_comp]
  have he : (A : V n →ₗ[ℝ] V n).comp A.symm.toLinearMap = LinearMap.id := by
    ext x i
    simp
  rw [he,LinearMap.toMatrix'_id]

theorem root_pd {A : Frame n} (hp : (mat A).PosDef) : (mat A.symm).PosDef := by
  have he : mat A.symm = (mat A)⁻¹ := by
    have h := congrArg ((mat A)⁻¹ * ·) (mat_right A)
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((mat A).isUnit_iff_isUnit_det.mp hp.isUnit),Matrix.one_mul,Matrix.mul_one] at h
    exact h
  rw [he]
  exact hp.inv

theorem root_square {A : Frame n} {M : Sq n} (hw : mat A * M * mat A = 1) :
    mat A.symm * mat A.symm = M := by
  have he := congrArg (fun X => mat A.symm * X * mat A.symm) hw

  have hh : mat A.symm * mat A = 1 := mat_right A.symm
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hh,Matrix.one_mul,
    Matrix.mul_assoc,mat_right,Matrix.mul_one,Matrix.mul_one] at he
  exact he.symm

theorem gram {A O : Frame n} (hp : (mat A).PosDef) {M : Sq n}
    (hw : mat A * M * mat A = 1) (ho : Orthogonal O) :
    (1+perturb A O) * (1+perturb A O)ᵀ = M := by
  have he : 1+perturb A O = mat A.symm * mat O := by unfold perturb; abel
  rw [he,transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (mat O),
    show mat O * (mat O)ᵀ = 1 from ho, Matrix.one_mul,
    (Matrix.isHermitian_iff_isSymm.mp (root_pd hp).isHermitian).eq]
  exact root_square hw

theorem eig_of_sq {S : Sq n} (hs : S.PosDef) {c : ℝ} (hc : 0 < c)
    (x : V n) (he : (S*S) *ᵥ x = c^2 • x) : S *ᵥ x = c • x := by
  have hu : (S+c • (1:Sq n)).PosDef := hs.add (Matrix.PosDef.one.smul hc)
  have hz : (S+c • (1:Sq n)) *ᵥ (S *ᵥ x - c • x) = 0 := by
    rw [add_mulVec,smul_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec,he,
      mulVec_smul,smul_sub,smul_smul,sq]
    abel
  have h := congrArg (fun v => (S+c • (1:Sq n))⁻¹ *ᵥ v) hz

  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _
    ((S+c • (1:Sq n)).isUnit_iff_isUnit_det.mp hu.isUnit),one_mulVec,mulVec_zero] at h
  exact sub_eq_zero.mp h

def alpha (n : ℕ) (r q : ℝ) := Real.sqrt (1+r - n*q)
def beta (r : ℝ) := Real.sqrt (1+r)
def drift (n : ℕ) (r q : ℝ) := beta r - alpha n r q

theorem spectral {S : Sq n} (hs : S.PosDef) {r q : ℝ} (hn : 0 < n)
    (he : ∀ i j, (S*S) i j = (1+r) * (1:Sq n) i j - q)
    (hr : 0 < 1+r) (hq : 0 < 1+r - n*q) (i j : Fin n) :
    S i j = beta r * (1:Sq n) i j - drift n r q / n := by
  have act (x : V n) (k : Fin n) :
      ((S*S) *ᵥ x) k = (1+r)*x k - q * ∑ l, x l := by
    simp only [mulVec,dotProduct,he,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [Matrix.one_apply,ite_mul]
  let e : V n := Pi.single j 1
  let u : V n := fun _ => 1
  have hu : S *ᵥ u = alpha n r q • u := by
    apply eig_of_sq hs (Real.sqrt_pos.mpr hq)
    ext k
    rw [act,Pi.smul_apply,smul_eq_mul,Real.sq_sqrt hq.le]
    simp [u,mul_comm]
  have hsum : ∑ l, (e - (n:ℝ)⁻¹ • u) l = 0 := by
    simp [e,u,Finset.sum_sub_distrib,hn.ne']
  have hv : S *ᵥ (e - (n:ℝ)⁻¹ • u) = beta r • (e - (n:ℝ)⁻¹ • u) := by
    apply eig_of_sq hs (Real.sqrt_pos.mpr hr)
    ext k
    rw [act,hsum,mul_zero,sub_zero,Pi.smul_apply,smul_eq_mul,Real.sq_sqrt hr.le]
  rw [mulVec_sub,mulVec_smul,hu] at hv
  have h := congrFun hv i
  have he' : e i = (1 : Sq n) i j := by simp [e,Pi.single_apply, Matrix.one_apply]
  have hS : (S *ᵥ e) i = S i j := by simp [e,mulVec,dotProduct,Pi.single_apply]
  simp only [Pi.sub_apply,hS,Pi.smul_apply,smul_eq_mul,he',u] at h
  unfold drift
  rw [div_eq_mul_inv]
  linarith

structure Rates (r q : ℕ → ℝ) (b : ℝ) : Prop where
  orth : Tendsto (fun n : ℕ => (n:ℝ) * r n) atTop (𝓝 0)
  main : Tendsto (fun n : ℕ => Real.sqrt n * ((n:ℝ) * q n)) atTop (𝓝 (2*b))

namespace Rates
variable {r q : ℕ → ℝ} {b : ℝ} (h : Rates r q b)
include h

theorem r_zero : Tendsto r atTop (𝓝 0) := by
  refine (h.orth.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity)

theorem nq : Tendsto (fun n : ℕ => (n:ℝ) * q n) atTop (𝓝 0) := by
  refine (h.main.div_atTop (sqrt_top (N := id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity)

theorem sr : Tendsto (fun n : ℕ => Real.sqrt n * r n) atTop (𝓝 0) := by
  refine (h.orth.div_atTop (sqrt_top (N := id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ / Real.sqrt n = _
  rw [div_eq_iff (by positivity : Real.sqrt n ≠ 0),mul_right_comm (Real.sqrt n),
    ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem pos : ∀ᶠ n in atTop, 0 < 1+r n ∧ 0 < 1+r n - n*q n := by
  have ht := h.r_zero.const_add 1
  have hu := ht.sub h.nq
  rw [add_zero] at ht
  rw [add_zero,sub_zero] at hu
  exact (ht.eventually (lt_mem_nhds zero_lt_one)).and (hu.eventually (lt_mem_nhds zero_lt_one))

theorem beta_rate : Tendsto (fun n => n * (beta (r n) - 1)) atTop (𝓝 0) := by
  have ht := (h.r_zero.const_add 1).sqrt.add_const 1
  rw [add_zero,Real.sqrt_one] at ht
  have he := h.orth.div ht (by norm_num)
  rw [zero_div] at he
  refine he.congr' ?_
  filter_upwards [h.pos] with n hn
  simp only [Pi.div_apply]
  rw [beta,div_eq_iff (by positivity : Real.sqrt (1+r n)+1 ≠ 0)]
  nlinarith only [congrArg ((n:ℝ)* ·) (Real.sq_sqrt hn.1.le)]

theorem drift_rate :
    Tendsto (fun n : ℕ => Real.sqrt n * drift n (r n) (q n)) atTop (𝓝 b) := by
  have ht := (h.r_zero.const_add 1).sqrt.add (((h.r_zero.const_add 1).sub h.nq).sqrt)
  rw [add_zero,sub_zero, Real.sqrt_one] at ht
  have he := h.main.div ht (by norm_num)
  rw [show 2*b/(1+1) = b by ring] at he
  refine he.congr' ?_
  filter_upwards [h.pos] with n hn
  have hp := Real.sqrt_pos.mpr hn.1
  simp only [Pi.div_apply]
  rw [drift,alpha,beta,div_eq_iff (by positivity :
    Real.sqrt (1+r n)+Real.sqrt (1+r n - n*q n) ≠ 0),mul_assoc,mul_comm (_ - _),← sq_sub_sq]
  rw [Real.sq_sqrt hn.1.le,Real.sq_sqrt hn.2.le]
  ring

theorem drift_zero : Tendsto (fun n => drift n (r n) (q n)) atTop (𝓝 0) := by
  refine (h.drift_rate.div_atTop (sqrt_top (N := id) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity)

end Rates

end Diagonal.Transition.Crossing
