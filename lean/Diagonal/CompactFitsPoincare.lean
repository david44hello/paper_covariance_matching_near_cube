-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsSum
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

open scoped NNReal

/-- Poincaré in the form used after whitening. R bounds the standard
deviation in every unit direction, here via the raw second moment.
G bounds the Euclidean length of the gradient at each point. -/
def Poincare (P : ℝ) : Prop :=
  ∀ {m : ℕ} (g : Density m), IsLaw g → OnCube g → ∀ R : ℝ, 1 ≤ R → Op g R →
    ∀ F G : V m → ℝ, ContDiff ℝ 1 F → Continuous G →
      (∀ x v : V m, N v ≤ 1 → |deriv (fun t : ℝ => F (x+t • v)) 0| ≤ G x) →
        (∫ x, F x^2*g x) ≤ (∫ x, F x*g x)^2 + P*R^2*(∫ x, G x^2*g x)

variable {P : ℝ} {g : Density n} {F : Density n}

theorem Lip.directional (h : Paths.Lip F K) (x v : V n) (hv : N v ≤ 1) :
    |deriv (fun t : ℝ => F (x+t • v)) 0| ≤ K := by
  let k : ℝ≥0 := ⟨K,h.2.1⟩
  have hl : LipschitzWith k (fun t : ℝ => F (x+t • v)) := by
    refine LipschitzWith.of_dist_le_mul fun t u => ?_
    rw [Real.dist_eq,Real.dist_eq]
    refine (h.2.2 _ _).trans ?_
    rw [add_sub_add_left_eq_sub,← sub_smul]
    change K * N (fun j => (t-u)*v j) ≤ K * |t-u|
    rw [N_mult]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hv) h.2.1
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz hl

theorem pc_variance (hp : Poincare P) (hg : IsLaw g) (ho : OnCube g)
    (hr : 1 ≤ R) (hR : Op g R) (hF : ContDiff ℝ 1 F) (hl : Paths.Lip F K) :
    (∫ x, (F x - ∫ y, F y*g y)^2 * g x) ≤ P*R^2*K^2 := by
  let m := ∫ y, F y*g y
  let Z := fun x => F x - m
  have hc : ContDiff ℝ 1 Z := hF.sub contDiff_const
  have hl' : Paths.Lip Z K := ⟨hc.continuous,hl.2.1,
    fun x y => by simpa [Z] using hl.2.2 x y⟩
  have h0 : (∫ x, Z x *g x) = 0 := by
    simp only [Z,sub_mul]
    rw [integral_sub (Linear.continuous_int hF.continuous hg.integrable ho)
      (hg.integrable.const_mul _),integral_const_mul,hg.mass,mul_one]
    exact sub_self _
  have he := hp g hg ho R hr hR Z (fun _ => K) hc continuous_const (Lip.directional hl')
  rw [h0, integral_const_mul, hg.mass] at he
  simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_one] using he

theorem pc_fourth (hp : Poincare P) (hP : 0 < P) (hg : IsLaw g) (ho : OnCube g)
    (hr : 1 ≤ R) (hR : Op g R) (hF : ContDiff ℝ 1 F) (hl : Paths.Lip F K) :
    (∫ x, (F x - ∫ y, F y*g y)^4 * g x) ≤ 5 * (P*R^2*K^2)^2 := by
  let m := ∫ y, F y*g y
  let Z := fun x => F x - m
  have hc : ContDiff ℝ 1 Z := hF.sub contDiff_const
  have hl' : Paths.Lip Z K := ⟨hc.continuous,hl.2.1,
    fun x y => by simpa [Z] using hl.2.2 x y⟩
  have hnon : 0 ≤ ∫ x, Z x ^ 2 * g x := integral_nonneg
    (fun x => mul_nonneg (sq_nonneg _) (hg.nonneg _))
  have hv : (∫ x, Z x^2 * g x) ≤ P*R^2*K^2 := pc_variance hp hg ho hr hR hF hl
  have hdir (x v : V n) (h : N v ≤ 1) :
      |deriv (fun t : ℝ => (Z (x+t • v))^2) 0| ≤ (2*K)*|Z x| := by
    let U := fun t : ℝ => Z (x + t • v)
    have hu : DifferentiableAt ℝ U 0 :=
      ((hc.differentiable (by norm_num)).comp
        (show Differentiable ℝ (fun t : ℝ => x + t • v) by fun_prop)) 0
    have hd : HasDerivAt (fun t => U t ^ 2) (2*U 0*deriv U 0) 0 := by
      simpa [Pi.pow_def] using hu.hasDerivAt.pow 2
    rw [hd.deriv, show U 0 = Z x by simp [U],abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Lip.directional hl' x v h) (by norm_num)) (abs_nonneg _)
  have he := hp g hg ho R hr hR (fun x => Z x ^ 2) (fun x => (2*K)*|Z x|)
    (hc.pow 2) (continuous_const.mul hc.continuous.abs) hdir
  simp only [mul_pow,sq_abs,← pow_mul,show 2*2 = 4 by norm_num,
    mul_assoc ((2:ℝ)^2 * K^2),integral_const_mul] at he
  change (∫ x, Z x ^ 4 * g x) ≤ _
  have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ P*R^2*K^2 by positivity)
  linarith only [he,hh,pow_le_pow_left₀ hnon hv 2]

theorem smooth_project (hh : ContDiff ℝ 1 h) (v : V n) : ContDiff ℝ 1 (project h v) := by
  unfold project
  fun_prop

theorem fourth_section (hp : Poincare P) (hP : 0 < P) (hf : IsLaw f) (ho : OnCube f)
    {x : ℝ} {A : Law (Fin n)} (ha : Represents f i x A) (hr : 1 ≤ R)
    (hR : Op (Affinity.cond f i x) R)
    (hh : ContDiff ℝ 1 h) (hK : 0 ≤ K) (hl : ∀ x y, |h x - h y| ≤ K*|x-y|) :
    Moment4 A h (5*(P*R^2*K^2)^2) := by
  intro v hv
  obtain ⟨hg,hg'⟩ := cond_law hf ho i x ha.1
  let m := expect A (obs h v)
  have he : m = ∫ y, project h v y * Affinity.cond f i x y :=
    ha.2 _ (project_cont hh.continuous v)
  have h4 : Continuous (fun y => (project h v y-m)^4) :=
    ((project_cont hh.continuous _).sub continuous_const).pow 4
  refine (ha.2 _ h4).le.trans ?_
  rw [he]
  exact pc_fourth hp hP hg hg' hr hR (smooth_project hh _) (project_lip hh.continuous hK hl hv)

end Diagonal.CompactFits

