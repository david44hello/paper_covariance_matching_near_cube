-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingRoot
public import Diagonal.CrossingSpectrum
public import Diagonal.CrossingUpper

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open LogConcaveEntropy278.Affine (mat)

def ident (n : ℕ) : Frame n := LinearEquiv.refl ℝ (V n)
theorem ident_mat (n : ℕ) : mat (ident n) = 1 :=
  LinearMap.toMatrix'_id

theorem ident_orth (n : ℕ) : Orthogonal (ident n) := by
  rw [Orthogonal,ident_mat,transpose_one,Matrix.one_mul]

def form (P : Sq n) (u d : ℝ) : Prop :=
  ∀ i j, P i j = u * (1:Sq n) i j - d / n

variable {P : Sq n} {u d : ℝ}

theorem form_row (h : form P u d) (i : Fin n) :
    rowLen P i ≤ |u| + |d|/Real.sqrt n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have he : P i = Pi.single i u + (fun _ => -(d/n)) := by
    ext j
    by_cases hij : i = j
    · subst j; simp [h i i,sub_eq_add_neg]
    simp [h i j,hij,Ne.symm hij]
  change Match.row P i ≤ _
  rw [Match.row_norm, he]
  let x := (WithLp.toLp 2 (Pi.single i u) : EuclideanSpace ℝ (Fin n))
  let y := (WithLp.toLp 2 (fun _ => -(d/n)) : EuclideanSpace ℝ (Fin n))
  change ‖x+y‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp [x]
  · apply le_of_sq_le_sq _ (by positivity)
    simp only [y,EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity : 0 ≤
      ∑ j : Fin n, ‖(WithLp.toLp 2 (fun _ : Fin n => -(d/n)) : EuclideanSpace ℝ (Fin n)) j‖^2)]
    simp [Real.norm_eq_abs, Finset.sum_const, div_pow]
    field_simp
    exact le_rfl

theorem form_diag (h : form P u d) (hn : 0 < n) :
    diagSum P Finset.univ ≤ |n*u| + |d| := by
  unfold form at h
  simp only [diagSum,h,Matrix.one_apply_eq,mul_one,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact abs_sub _ _

theorem form_compare (h : form P u d) (hn : 0 < n) :
    |shiftMean (Envelope.erase P Finset.univ) - response (fun _ : Fin n => d) 0| ≤ |d| := by
  let v : V n := fun _ => d
  rw [shiftMean,response,← avg_const n |d|]
  simp only [mul_comm (cube n _)]
  change |avg (fun x => Real.exp (-shifts (Envelope.erase P Finset.univ) x / 2)) - avg (fun x => lap (v ⬝ᵥ x + 0))| ≤ _
  refine avg_err (good_cont (by fun_prop)) (good_cont (by unfold dotProduct; fun_prop))
    (good_cont continuous_const) fun x hx => ?_
  let R := Envelope.erase P Finset.univ
  have hr (i : Fin n) : |(R *ᵥ x) i - (-(v ⬝ᵥ x)/n)| ≤ |d| / n := by
    have he : R i = (fun _ => -(d/n)) + Pi.single i (d/n) := by
      ext j
      by_cases hij : i = j
      · subst j; simp [R,Envelope.erase]
      simp [R,Envelope.erase,hij,Ne.symm hij,h i j]
    change |R i ⬝ᵥ x - _| ≤ _
    rw [he,add_dotProduct,single_dotProduct]
    have hh : ((fun _ => -(d/n)) : V n) ⬝ᵥ x = -(v ⬝ᵥ x)/n := by
      simp only [dotProduct,v,← Finset.mul_sum]; ring
    rw [hh,add_sub_cancel_left,abs_mul,abs_div,Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (hx i)
  have he : |v ⬝ᵥ x| = ∑ _i : Fin n, |-(v ⬝ᵥ x)/n| := by
    simp only [abs_div,abs_neg,Nat.abs_cast,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hc : abs (shifts R x - |v ⬝ᵥ x|) ≤ |d| := by
    rw [he,shifts,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      fun i _ => (abs_abs_sub_abs_le _ _).trans (hr i)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact le_rfl
  have hh : 0 ≤ shifts R x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [add_zero]
  have hp := lap_lip (shifts R x) (v ⬝ᵥ x |> abs)
  simpa only [lap,abs_abs,abs_of_nonneg hh] using hp.trans hc

theorem ident_regular {P : Matrices} {r q : ℕ → ℝ} {b : ℝ} (hr : Rates r q b)
    (hf : ∀ᶠ n in atTop, form (P n) (beta (r n)-1) (drift n (r n) (q n))) :
    Regular (N := id) P (fun _ => Finset.univ) := by
  let u := fun n => beta (r n)-1
  let d := fun n => drift n (r n) (q n)
  have ht : Tendsto (fun n : ℕ => |(n:ℝ)*u n| + |Real.sqrt n * d n|) atTop (𝓝 |b|) := by
    simpa only [abs_zero,zero_add] using hr.beta_rate.abs.add hr.drift_rate.abs
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u,beta] using (hr.r_zero.const_add 1).sqrt.sub_const 1
  have hv : Tendsto (fun n : ℕ => |u n| + |d n|/Real.sqrt n) atTop (𝓝 0) := by
    simpa using hu.abs.add (hr.drift_zero.abs.div_atTop (sqrt_top (N:=id) tendsto_id))
  refine ⟨⟨|b|+1,?_⟩,fun ε hε => ?_,?_⟩
  · filter_upwards [hf, ht.eventually_le_const (lt_add_one _),eventually_gt_atTop 0] with n hn he hn'
    refine (Finset.sum_le_sum fun i _ => form_row hn i).trans ?_
    change _ ≤ |b|+1
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) he
    simp only [u,d,abs_mul,Nat.abs_cast,abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    congr 1
    rw [← mul_div_assoc,div_eq_iff (by positivity : Real.sqrt n ≠ 0),mul_right_comm (Real.sqrt n),← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  · filter_upwards [hf,hv.eventually_le_const hε] with n hn he i _
    exact (form_row hn i).trans he
  · have hh := hr.beta_rate.abs.add hr.drift_zero.abs
    simp only [abs_zero,add_zero] at hh
    exact squeeze_zero' (Eventually.of_forall fun _ => diagSum_nn _ _)
      ((hf.and (eventually_gt_atTop 0)).mono fun n h => form_diag h.1 h.2) hh

theorem ident_limit {A : Basis} {b : ℝ} {r q : ℕ → ℝ} (hb : 0 < b)
    (hr : Rates r q b)
    (hg : ∀ᶠ n in atTop, (mat (A n).symm).PosDef ∧ ∀ i j,
      (mat (A n).symm * mat (A n).symm : Sq n) i j = (1+r n)*(1:Sq n) i j - q n) :
    Tendsto (fun n => hit (A n) (ident n)) atTop (𝓝 (Phi b)) := by
  let R := fun n => perturb (A n) (ident n)
  let d := fun n => drift n (r n) (q n)
  let v := fun n => (fun _ : Fin n => d n)
  have hf : ∀ᶠ n in atTop, form (R n) (beta (r n)-1) (d n) := by
    filter_upwards [hg,hr.pos,eventually_gt_atTop 0] with n hn hp hdim i j
    unfold R perturb
    rw [ident_mat,Matrix.mul_one,
      Matrix.sub_apply,spectral hn.1 hdim hn.2 hp.1 hp.2]
    unfold d; ring
  have he : Tendsto (fun n => energy (v n)) atTop (𝓝 (b^2)) := by
    refine (hr.drift_rate.pow 2).congr (fun n => ?_)
    simp [energy,v,d,mul_pow]
  have hv : Tendsto (fun n => response (v n) 0) atTop (𝓝 (Phi b)) := by
    rw [← limit_zero hb.le]
    exact response_limit (N:=id) v (by simpa only [abs_zero] using hr.drift_zero.abs)
      (Eventually.of_forall fun _ _ => le_rfl) he tendsto_const_nhds
  apply hit_limit (N:=id) A ident (ident_regular hr hf)
  apply hv.congr_dist
  have ht := hr.drift_zero.abs
  rw [abs_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hf,eventually_gt_atTop 0] with n hn hdim
  rw [dist_comm,Real.dist_eq]
  exact form_compare hn hdim

end Diagonal.Transition.Crossing
