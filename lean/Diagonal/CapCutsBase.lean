-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeRetention
public import Diagonal.CapOrderRows

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

/-- The bound is uniform in the row and coordinate, for fixed model. -/
def Flat (u : ∀ n, V n) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, |u n i| * Real.sqrt n ≤ C

variable (X : Cuts b M B)

theorem axes_flat :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j i, |X.u n j i| * Real.sqrt n ≤ C := by
  let K := fun i => (Real.sqrt (M.p i/2))⁻¹
  have hk (i) : 0 < K i := by have := M.positive i; unfold K; positivity
  refine ⟨1 + ∑ i, K i, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (hk i).le), ?_⟩
  have hv : ∀ᶠ n in atTop, ∀ i, M.p i/2 < (B n).propn i :=
    eventually_all.mpr fun i => (X.exactB.2 i).eventually_const_lt (by linarith [M.positive i])
  filter_upwards [hv,eventually_gt_atTop 0] with n hn hn' j i
  have hu (l) : |X.O l j| ≤ 1 := by
    have h := congrArg (fun A : Sq M.k => A j j) X.right
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow, ← h]
    exact Finset.single_le_sum (f:=fun k => X.O k j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  have ht (l) : |(B n).U i l| * Real.sqrt n ≤ K l := by
    have hp := M.positive l
    rw [Blocks.U,Matrix.of_apply]
    split
    · rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((B n).J l).card)⁻¹)]
      have h := hn l
      rw [Blocks.propn,lt_div_iff₀ (by positivity : 0 < (n:ℝ))] at h
      have hv : 0 < (((B n).J l).card:ℝ) := lt_trans (by positivity) h
      have he := Real.sqrt_le_sqrt h.le
      rw [Real.sqrt_mul (by positivity)] at he
      unfold K
      rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rwa [mul_comm]
    · simpa using (hk l).le
  simp only [u,axes,Matrix.transpose_apply,Matrix.mul_apply]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hu l))
    (Real.sqrt_nonneg _)).trans (ht l)

theorem flat (j : Fin M.k) : Flat (fun n => X.u n j) := by
  obtain ⟨C,hC,he⟩ := X.axes_flat
  exact ⟨C,hC,he.mono fun _ h => h j⟩

theorem ortho : ∀ᶠ n in atTop, ∀ i j, X.u n i ⬝ᵥ X.u n j = (1:Sq M.k) i j := by
  filter_upwards [eventually_nonempty X.exactB] with n hn
  have he : X.u n * (X.u n)ᵀ = 1 := by
    unfold u axes
    rw [transpose_transpose, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X.Oᵀ,
      Blocks.orthonormal hn, Matrix.mul_one, X.right]
  intro i j
  exact congrArg (fun A : Sq M.k => A i j) he

theorem units : ∀ᶠ n in atTop, ∀ j, X.u n j ⬝ᵥ X.u n j = 1 :=
  (eventually_nonempty X.exactB).mono fun _ hn => axes_unit hn X.right

theorem mass : ∀ᶠ n in atTop, ∀ j, (∫ x in X.cap n j, cube n x) = X.l j * rate b n :=
  X.levels.mono fun _ hn j => (hn j).2

theorem cap_meas (n : ℕ) (j : Fin M.k) : MeasurableSet (X.cap n j) :=
  measurableSet_lt measurable_const (dot_cont _).abs.measurable

theorem cap_union (n : ℕ) (x : V n) (hx : x ∈ Q n) :
    x ∈ (X.K n)ᶜ ↔ ∃ j, x ∈ X.cap n j := by
  simp [K,cut,cap,u,hx]

theorem tv_le : ∀ᶠ n in atTop, tv (X.laws n) (cube n) ≤ rate b n := by
  filter_upwards [X.bodies,X.mass] with n hn hm
  have h := (union_estimates (X.cap n) (X.cap_meas n) hn.1.1.measurableSet (X.cap_union n)).2
  rw [laws,tv_cut hn.1 (fun _ hx => hx.1)]
  exact h.trans_eq (by simp only [hm, ← Finset.sum_mul,X.total,one_mul])

theorem project_move {K : ℝ} {v : V n} (hv : ∀ i, |v i| * Real.sqrt n ≤ K)
    (P : Frame n) (x : V n) (hx : x ∈ Q n) :
    |v ⬝ᵥ (P x - x)| ≤ K * Match.rows (mat P - 1) := by
  rw [dotProduct,Match.rows,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have he : ∑ j, (mat P-1) i j * x j = P x i - x i := by
    rw [mat_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [abs_mul,Pi.sub_apply,← he]
  refine (mul_le_mul_of_nonneg_left (row_dot _ x hx i) (abs_nonneg _)).trans ?_
  rw [mul_comm (Match.row _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv i) (Real.sqrt_nonneg _)

theorem displacement {C : ℝ} (hC : 0 < C) (hr : LocalRows C) : X.Displacement := by
  obtain ⟨K,hK,hflat⟩ := X.axes_flat
  have hlim := (rate_zero b).const_mul (2*C)
  rw [mul_zero] at hlim
  refine ⟨K*(2*C),by positivity,?_⟩
  filter_upwards [X.tv_le,hflat,X.bodies,eventually_gt_atTop 0,
    hlim.eventually_lt_const zero_lt_one] with n ht hu hk hn hs A hA
  obtain ⟨P,he,hp⟩ := hr hn A
  have htri := Match.tv_triangle (cube_isLaw n) hk.1.isLaw (reference_isLaw A)
  have heq : tv (cube n) (X.laws n) = tv (X.laws n) (cube n) := by
    simp only [tv,abs_sub_comm (cube n _)]
  have hh : tv (cube n) (reference A) ≤ 2 * rate b n := by
    change tv (cube n) (reference A) ≤ tv (cube n) (X.laws n) + tv (X.laws n) (reference A) at htri
    linarith
  have hm := hp.trans (show C * tv (cube n) (reference A) ≤ 2*C*rate b n by
    linarith only [mul_le_mul_of_nonneg_left hh hC.le])
  have hrow := (min_le_iff.mp hm).resolve_left (not_le.mpr hs)
  refine ⟨P,he,fun x hx j => ?_⟩
  rw [mul_assoc K]
  exact (project_move (hu j) P x hx).trans (mul_le_mul_of_nonneg_left hrow hK.le)

end Diagonal.Envelope.Cuts
