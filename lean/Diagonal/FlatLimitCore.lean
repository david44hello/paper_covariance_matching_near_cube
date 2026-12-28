-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitCube

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ}

def ht (n : ℕ) := (volume.real (Q n))⁻¹

lemma ht_pos (n) : 0 < ht n := by rw [ht,cubeVolume]; positivity

def sgn (s : Bool) : ℝ := if s then 1 else -1

lemma abs_sgn (s) : |sgn s| = 1 := by cases s <;> norm_num [sgn]

def corner (σ : Fin n → Bool) (a b : ℝ) :=
  {x : V n | ∀ i, sgn (σ i)*x i ∈ Ioo a b}

def closedCorner (σ : Fin n → Bool) (a b : ℝ) :=
  {x : V n | ∀ i, sgn (σ i)*x i ∈ Icc a b}

lemma corner_open (σ : Fin n → Bool) (a b) : IsOpen (corner σ a b) := by
  unfold corner
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_const.mul (continuous_apply i))
lemma corner_closed (σ : Fin n → Bool) (a b) : IsClosed (closedCorner σ a b) := by
  unfold closedCorner
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_const.mul (continuous_apply i))

lemma corner_nonempty (σ : Fin n → Bool) {a b : ℝ} (hab : a < b) :
    (corner σ a b).Nonempty := by
  refine ⟨fun i => sgn (σ i) * ((a+b)/2),fun i => ?_⟩
  rw [← mul_assoc,← sq,← sq_abs,abs_sgn,one_pow,one_mul]
  exact ⟨by linarith,by linarith⟩

lemma corner_sub (σ : Fin n → Bool) (a b) : corner σ a b ⊆ closedCorner σ a b :=
  fun _ hx i => Ioo_subset_Icc_self (hx i)
lemma closed_sub (σ : Fin n → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    closedCorner σ a b ⊆ Q n := by
  intro x hx i
  have hi := hx i
  have h : |sgn (σ i)*x i| ≤ 1 := by rw [abs_of_nonneg (ha.trans hi.1)]; exact hi.2.trans hb
  rwa [abs_mul,abs_sgn,one_mul] at h

lemma corner_vol (σ : Fin n → Bool) {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    0 < volume.real (corner σ a b) := by
  exact ENNReal.toReal_pos ((corner_open σ a b).measure_pos volume (corner_nonempty σ hab)).ne'
    (measure_ne_top_of_subset ((corner_sub σ a b).trans (closed_sub σ ha hb))
      (Q_body _).1.measure_lt_top.ne)

lemma superlevel {p : Density n} (hp : IsLaw p) {L : ℝ} (hL : 0 < L) :
    Convex ℝ {x | L ≤ p x} := by
  intro x hx y hy a b ha hb hab
  have h₁ : 0 < p x := hL.trans_le hx
  have h₂ : 0 < p y := hL.trans_le hy
  have h₃ := hp.concave.1 h₁ h₂ ha hb hab
  have h := hp.concave.2 h₁ h₂ ha hb hab
  simp only [smul_eq_mul] at h
  exact (Real.log_le_log_iff hL h₃).mp (by
    linarith only [h,mul_le_mul_of_nonneg_left (Real.log_le_log hL hx) ha,
      mul_le_mul_of_nonneg_left (Real.log_le_log hL hy) hb,
      congrArg (fun c => c*Real.log L) hab])

/-- Fix the prescribed coordinates successively. At each step combine
two points differing in the requested sign, keeping the remaining
one-sided inequalities and the previously prescribed coordinates. -/
lemma convex_cover {S : Set (V n)} (hc : Convex ℝ S) {r : ℝ}
    (hs : ∀ σ : Fin n → Bool, ∃ y ∈ S, ∀ i, r < sgn (σ i)*y i)
    (x : V n) (hx : ∀ i, |x i| ≤ r) : x ∈ S := by
  classical
  have aux (s : Finset (Fin n)) (σ : Fin n → Bool) :
      ∃ y ∈ S, (∀ i ∈ s, y i = x i) ∧ ∀ i ∉ s, r < sgn (σ i)*y i := by
    induction s using Finset.induction_on generalizing σ with
    | empty =>
      obtain ⟨y,hy,h⟩ := hs σ
      exact ⟨y,hy,by simp,fun i _ => h i⟩
    | @insert i s hi ih =>
      obtain ⟨u,hu,hus,hu'⟩ := ih (Function.update σ i false)
      obtain ⟨v,hv,hvs,hv'⟩ := ih (Function.update σ i true)
      have hl := hu' i hi
      have hr := hv' i hi
      simp [sgn] at hl hr
      have hx' := abs_le.mp (hx i)
      have hd : 0 < v i-u i := by linarith
      let a := (v i-x i)/(v i-u i)
      let b := (x i-u i)/(v i-u i)
      have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
      have hab : a+b=1 := by unfold a b; field_simp; ring
      refine ⟨a • u + b • v,hc hu hv ha hb hab,?_,?_⟩
      · intro j hj
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rcases Finset.mem_insert.mp hj with rfl|h
        · unfold a b; field_simp; ring
        rw [hus j h,hvs j h,← add_mul,hab,one_mul]
      intro j hj
      have hne : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
      have h₁ := hu' j hjs
      have h₂ := hv' j hjs
      rw [Function.update_of_ne hne] at h₁ h₂
      have hm : r < a*(sgn (σ j)*u j)+b*(sgn (σ j)*v j) := (convex_Ioi r) h₁ h₂ ha hb hab
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [hm]
  obtain ⟨y,hy,he,_⟩ := aux Finset.univ (fun _ => true)
  rwa [← show y = x from funext fun i => he i (Finset.mem_univ _)]

lemma midpoint {p : Density n} (hp : IsLaw p) {x y : V n}
    (hx : 0 < p x) (hy : 0 < p y) :
    p x*p y ≤ p ((1/2:ℝ) • x + (1/2:ℝ) • y)^2 := by
  have hh := hp.concave.1 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hl := hp.concave.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← Real.log_le_log_iff (mul_pos hx hy) (pow_pos hh _),Real.log_mul hx.ne' hy.ne',Real.log_pow]
  simp only [smul_eq_mul] at hl
  norm_num
  linarith only [hl]

end Diagonal.FlatLimit
