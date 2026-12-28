-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PredictionError
public import Diagonal.EnvelopeMoments
public import Diagonal.CapOrderPerm
public import Diagonal.CapOrderLimit
public import Diagonal.CrossingMass

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Transition.CompareCaps
open LogConcaveEntropy278.Affine (mat transform mat_apply)
variable {n : ℕ} {f : Density n} {u : V n} {p : ℝ}

/-- Reflect a signed diagonal onto the positive diagonal, preserving the
reference cube exactly. -/
def reflect (u : V n) : Frame n :=
  CapOrder.col (Equiv.refl _) (fun i => if 0 ≤ u i then 1 else -1)
    (fun i => by split <;> norm_num)

theorem reflect_cube (u : V n) : transform (reflect u) 0 (cube n) = cube n := by
  rw [← reference_transform]
  have h (i : Fin n) (x : V n) : |(if 0 ≤ u i then (1:ℝ) else -1) * x i| = |x i| := by
    split <;> simp
  have he : reflect u '' Q n = Q n := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact (h i y).trans_le (hy i)
    intro hx
    exact ⟨(reflect u).symm x,fun i => (h i x).trans_le (hx i),
      (reflect u).apply_symm_apply x⟩
  rw [reference,he]
  rfl

theorem axis_reflect (hu : Signed u) : axis n ᵥ* mat (reflect u) = u := by
  ext j
  have h (i : Fin n) : mat (reflect u) i j =
      (if 0 ≤ u i then (1:ℝ) else -1) * (Pi.single j (1:ℝ) : V n) i := by
    change _ = reflect u (Pi.single j 1) i
    rw [mat_apply]
    simp [Pi.single_apply, mul_ite]
  simp only [vecMul,dotProduct,h,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,axis]
  have hj := hu j
  rw [one_div] at hj
  split
  · simp [← hj,abs_of_nonneg (by assumption : 0 ≤ u j)]
  · rw [← hj,abs_of_neg (by linarith)]; ring

theorem proj_quad (f : Density n) (v : V n) : projVar f v = v ⬝ᵥ (cov f *ᵥ v) := by
  simp only [projVar,dotProduct,mulVec,Finset.mul_sum,mul_assoc]

theorem reflect_proj (hf : IsLaw f) (hu : Signed u) :
    projVar (transform (reflect u) 0 f) (axis n) = projVar f u := by
  have hc : cov (transform (reflect u) 0 f) =
      mat (reflect u) * cov f * (mat (reflect u))ᵀ :=
    (hf.asLogLaw.affine (reflect u) 0).2.1
  rw [proj_quad,proj_quad,hc,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    mulVec_transpose,axis_reflect hu]

/-- Normalize before passing to limits, so there is no division by the
limiting transition parameter. -/
def W (f : Density n) (p : ℝ) : Sq n :=
  (2 * entropyScale p)⁻¹ • (1 - (3:ℝ) • cov f)

theorem entropy_pos (hp : p ∈ Ioo (0:ℝ) 1) : 0 < entropyScale p :=
  mul_pos hp.1 (Real.log_pos (one_lt_one_div hp.1 hp.2))

theorem W_proj (hn : 0 < n) (f : Density n) (p : ℝ) :
    axis n ⬝ᵥ (W f p *ᵥ axis n) =
      (1 - 3 * projVar f (axis n)) / (2 * entropyScale p) := by
  rw [W,smul_mulVec,sub_mulVec,one_mulVec,smul_mulVec,dotProduct_smul,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,axis_unit hn,proj_quad,div_eq_inv_mul]

theorem W_scale (hp : p ∈ Ioo (0:ℝ) 1) (f : Density n) :
    (2 * entropyScale p) • W f p = 1 - (3:ℝ) • cov f := by
  have ht := entropy_pos hp
  rw [W, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem W_bound (hf : IsLaw f) (hc : Centered f) (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : p < Match.Shells.params.D) (he : tv f (cube n) = p) :
    ‖W f p‖ ≤ 1 + Prediction.error p / 2 := by
  subst p
  obtain ⟨D,hD,htr,_,herr⟩ := Prediction.approximate hf hc hp.1 hp.2 hd
  have ht := entropy_pos hp
  let r := 2 * entropyScale (tv f (cube n))
  have hr : 0 < r := by unfold r; positivity
  have hD' : ‖r • D‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ((Envelope.frob_le_trace hD).trans htr)
  apply le_of_mul_le_mul_left _ hr
  rw [← Real.norm_of_nonneg hr.le, ← norm_smul, Real.norm_of_nonneg hr.le,
    W_scale hp, norm_sub_rev]
  have hi (X : Sq n) : ‖X‖ ≤ ‖X + r • D‖ + ‖r • D‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (X + r • D) (r • D)
  refine (hi _).trans ((add_le_add herr hD').trans_eq ?_)
  unfold r
  ring

variable {a t : ℕ → ℝ} {F G : Family} {U : Basis}

def InCubeFrame (F : Family) (a : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, IsLaw (F n) ∧ Centered (F n) ∧ tv (F n) (cube n) = a n

theorem norm_bound (ha : small a) (hf : InCubeFrame F a) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ‖W (F n) (a n)‖ ≤ 1 + δ := by
  intro δ hδ
  filter_upwards [hf, ha.1, ha.2.eventually_lt_const Match.Shells.params.posD,
    (Prediction.error_limit ha).eventually_lt_const (show 0 < 2*δ by positivity)]
    with n hn hp hd he
  exact (W_bound hn.1 hn.2.1 hp hd hn.2.2).trans (by linarith)

theorem cov_small (ha : small a) (hf : InCubeFrame F a) :
    ∀ᶠ n in atTop, ‖(3:ℝ) • cov (F n) - 1‖ ≤ 1/2 := by
  filter_upwards [ha.1,norm_bound ha hf 1 zero_lt_one,
    (CapOrder.entropy_zero ha).eventually_lt_const (by norm_num : (0:ℝ) < 1/8)]
    with n hp hw he
  have ht := entropy_pos hp
  rw [norm_sub_rev,← W_scale hp,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (by linarith)

theorem rank_one (ha : small a) (hf : InCubeFrame F a)
    (hl : ratio (fun n => 1 - 3 * projVar (F n) (axis n)) (fun n => 2 * entropyScale (a n))) :
    Tendsto (fun n => ‖W (F n) (a n) - vecMulVec (axis n) (axis n)‖) atTop (𝓝 0) := by
  have hu := (eventually_gt_atTop (0:ℕ)).mono fun _ hn => axis_unit hn
  have hp : Tendsto (fun n => axis n ⬝ᵥ (W (F n) (a n) *ᵥ axis n)) atTop (𝓝 1) := by
    unfold ratio at hl
    exact hl.congr' ((eventually_gt_atTop (0:ℕ)).mono fun _ hn => (W_proj hn _ _).symm)
  simpa only [one_smul] using Envelope.rank_one_limit
    (A := fun n => W (F n) (a n)) (u := axis) zero_le_one hu hp (norm_bound ha hf)

def model (t : ℕ → ℝ) : Family := fun n => CapOrder.raw n (t n)

theorem model_frame (h : TwoCapFamily a t U G) : InCubeFrame (model t) a := by
  filter_upwards [h] with n hn
  have hs := caps_body n hn.1
  exact ⟨hs.1.isLaw, Envelope.sym_center hs, CapOrder.tv_eq hn.1 hn.2.1⟩

theorem axis_defect (hn : 0 < n) (f : Density n) :
    CapOrder.defect ((3:ℝ) • cov f) = 1 - 3 * projVar f (axis n) := by
  have he (D : Sq n) : axis n ⬝ᵥ (D *ᵥ axis n) = (∑ i, ∑ j, D i j) / n := by
    simp only [axis,dotProduct,mulVec,← Finset.sum_mul,← Finset.mul_sum]
    rw [← mul_assoc, mul_comm _ (∑ i, ∑ j, D i j), mul_assoc,← sq,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), div_eq_mul_inv]
  rw [CapOrder.defect,← he, sub_mulVec,one_mulVec,smul_mulVec,dotProduct_sub,
    axis_unit hn,dotProduct_smul,smul_eq_mul,proj_quad]

theorem model_loss (ha : small a) (hm : moderate a) (h : TwoCapFamily a t U G) :
    ratio (fun n => 1 - 3 * projVar (model t n) (axis n)) (fun n => 2 * entropyScale (a n)) := by
  have hs := ha.2.const_sub 1
  rw [sub_zero] at hs
  have ht := ((Crossing.R_limit ha hm h).div hs one_ne_zero).div_const 2
  rw [div_one,div_self two_ne_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h,ha.1,eventually_gt_atTop 0] with n hn hp hd
  change CapOrder.R n (t n) / entropyScale (a n) / (1 - a n) / 2 = _
  rw [CapOrder.projection_eq hd hn.1 hn.2.1,axis_defect hd]
  have hx := sub_pos.mpr hp.2
  have he := entropy_pos hp
  unfold model
  field_simp

end Diagonal.Transition.CompareCaps
