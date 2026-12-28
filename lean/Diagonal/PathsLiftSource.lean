-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftFlat
public import Diagonal.CompactTestsBump
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

/-- The directional-gradient formulation used in CompactFits.Poincare.
Keeping the statement here allows the lift argument to be imported
without the later regression and Chord lemmas. -/
def Poincare (P : ℝ) : Prop :=
  ∀ {m : ℕ} (g : Density m), IsLaw g → OnCube g → ∀ R : ℝ, 1 ≤ R → Op g R →
    ∀ F G : V m → ℝ, ContDiff ℝ 1 F → Continuous G →
      (∀ x v : V m, N v ≤ 1 → |deriv (fun t : ℝ => F (x+t • v)) 0| ≤ G x) →
        (∫ x, F x^2*g x) ≤ (∫ x, F x*g x)^2 + P*R^2*(∫ x, G x^2*g x)

variable {B ρ H K P R A : ℝ} {h : ℝ → ℝ}
open scoped NNReal ContDiff

theorem smooth_data (ht : CompactTests.Test h K) :
    ∃ D : ℝ, 1 ≤ D ∧ (∀ x y, |h x-h y| ≤ D*|x-y|) ∧
      ∀ H, 128*D ≤ H → SmoothTest h H := by
  have hc := ht.smooth.continuous_deriv (by simp)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hl : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨by norm_num,by norm_num⟩)
  have hd (x : ℝ) : ‖deriv h x‖ ≤ L := by
    by_cases hx : |x| ≤ 1
    · exact hL x (abs_le.mp hx)
    have he : h =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1:ℝ)) continuous_const continuous_abs).mem_nhds
        (show 1 < |x| from not_le.mp hx)] with y hy
      exact ht.support y (by change 1 < |y| at hy; linarith)
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact hl
  let D := 1+K+L
  have hk := ht.pos
  have lip (x y : ℝ) : |h x - h y| ≤ D * |x-y| := by
    have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := h) (fun z _ => (ht.smooth.differentiable (by simp)) z)
      (fun z _ => hd z) (mem_univ y) (mem_univ x)
    simp only [Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_right (show L ≤ D by unfold D; linarith) (abs_nonneg _))
  have hD : 1 ≤ D := by unfold D; linarith
  refine ⟨D,hD,lip,?_⟩
  intro H hh
  have h1 (x : ℝ) : |h x| ≤ H/2 := by
    by_cases hx : |x| ≤ 1
    · unfold D at hh; linarith [ht.bdd x hx]
    rw [ht.support x (by linarith),abs_zero]
    linarith
  exact ⟨⟨by linarith,ht.cont,fun x y => (lip x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),h1,
    fun _ h => ht.support _ (by linarith),ht.zero,ht.normalized⟩,
    by linarith,fun x y => (lip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

theorem concentration (hp : Poincare P) (hf : IsLaw f) (ho : OnCube f)
    (hr : 1 ≤ R) (hR : Op f R) (hc : ContDiff ℝ 1 h) (hk : 0 ≤ K)
    (hl : ∀ x y, |h x - h y| ≤ K*|x-y|) (hh : P*K^2 ≤ H^2) (i : Fin (n+1)) :
    Concentration f i (256*R) H h := by
  intro u hu
  let F := fun x : V (n+1) => project h u (i.removeNth x)
  let m := ∫ x, F x * f x
  have hF : ContDiff ℝ 1 F := by
    unfold F project Fin.removeNth
    fun_prop
  let Z := fun x => F x - m
  have hZ : ContDiff ℝ 1 Z := hF.sub contDiff_const
  have hdir (x v : V (n+1)) (hv : N v ≤ 1) :
      |deriv (fun t : ℝ => Z (x+t • v)) 0| ≤ K := by
    let c : ℝ≥0 := ⟨K,hk⟩
    have hLip : LipschitzWith c (fun t : ℝ => Z (x+t • v)) := by
      refine LipschitzWith.of_dist_le_mul fun t s => ?_
      rw [Real.dist_eq,Real.dist_eq,show Z (x+t • v)-Z (x+s • v) =
        F (x+t • v)-F (x+s • v) by unfold Z; ring]
      refine ((project_lip hc.continuous hk hl hu).2.2 _ _).trans ?_
      have he : i.removeNth (x+t • v) - i.removeNth (x+s • v) =
          fun j => (t-s)*i.removeNth v j := by
        ext j
        simp only [Fin.removeNth,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [he,N_mult]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (N_remove hv i)) hk
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hLip
  have hz : (∫ x, Z x*f x) = 0 := by
    simp only [Z,sub_mul]
    rw [integral_sub (compact_int hf ho hF.continuous) (hf.integrable.const_mul m),
      integral_const_mul,hf.mass]
    simp [m]
  have hb := hp _ hf ho R hr hR Z (fun _ => K) hZ continuous_const hdir
  rw [hz,integral_const_mul,hf.mass] at hb
  refine ⟨m,hb.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg R),sq_nonneg (H*R)]

end Diagonal.Paths.Lifting
