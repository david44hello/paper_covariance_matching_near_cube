-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsCoupling
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

/-- The chord determined by ±1/2. No continuity is required for the
midpoint iteration. -/
theorem chord_center (F : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∃ M, ∀ t, |t| ≤ 1/2 → |F t| ≤ M)
    (hm : ∀ t u, |t| ≤ 1/2 → |u| ≤ 1/2 →
      |(F t + F u)/2 - F ((t+u)/2)| ≤ c)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    |F t - ((F (1/2) + F (-1/2))/2 + (F (1/2)-F (-1/2))*t)| ≤ 2*c := by
  let v := F (1/2)-F (-1/2)
  let b := (F (1/2)+F (-1/2))/2
  let G := fun x => F x - (b+v*x)
  let D := {x : ℝ | |x| ≤ 1/2}
  let A := (fun x => |G x|) '' D
  have hA : BddAbove A := by
    obtain ⟨M,hM⟩ := hb
    refine ⟨M+(|b|+|v|),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change |x| ≤ 1/2 at hx
    refine (abs_sub _ _).trans (add_le_add (hM _ hx) ((abs_add_le _ _).trans
      (add_le_add le_rfl ?_)))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have hsup : sSup A ≤ c + sSup A / 2 := by
    apply csSup_le ⟨|G t|,(show |G t| ∈ A from ⟨t,ht,rfl⟩)⟩
    rintro _ ⟨x,hx,rfl⟩
    change |x| ≤ 1/2 at hx
    have hs : ∃ u : ℝ, |u| ≤ 1/2 ∧ |2*x-u| ≤ 1/2 ∧ G u = 0 := by
      rcases le_total 0 x with h | h
      · refine ⟨1/2, by norm_num, abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hx).2]⟩,?_⟩
        unfold G b v
        ring
      refine ⟨-1/2, by norm_num, abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],by linarith⟩,?_⟩
      unfold G b v
      ring
    obtain ⟨u,hu,hv,he⟩ := hs
    have hle : |G (2*x-u)| ≤ sSup A := le_csSup hA (mem_image_of_mem _ hv)
    have hw := hm u (2*x-u) hu hv
    rw [show (u+(2*x-u))/2=x by ring,abs_le] at hw
    rw [abs_le] at hle ⊢
    unfold G at *
    constructor <;> linarith only [hw.1,hw.2,hle.1,hle.2,he]
  exact (show |G t| ≤ sSup A from le_csSup hA (mem_image_of_mem _ ht)).trans (by linarith)

/-- One scalar majorant simultaneously controls the tilt, curvature
length and the bad part of the interval. Its L¹ size suffices here. -/
structure Row (f : Density (n+1)) (i : Fin (n+1)) (s e : ℝ) where
  S : Sections f i (s^2)
  center : ∀ t : ℝ, |t| ≤ 1/2 → t ∈ S.I
  inside : ∀ t ∈ S.I, |t| < 1
  r : ℝ → ℝ
  nn : ∀ t, 0 ≤ r t
  inner : ∀ t : ℝ, |t| ≤ 1/2 → r t ≤ e
  integrable : Integrable (fun t => line t * r t)
  size : (∫ t, line t * r t) ≤ e
  shift : ∀ t : ℝ, |t| < 1 → |2*marginal f i t-1| ≤ r t
  upper : ∀ t : ℝ, |t| < 1 → marginal f i t ≤ 1
  outside : ∀ t : ℝ, |t| < 1 → t ∉ S.I → 1 ≤ r t
  deficit : ∀ t ∈ S.I, ∀ u ∈ S.I,
    Real.exp (gap (potential f i) t u) - 1 ≤ (r t+r u)^2
  length : ∀ t ∈ S.I, pathLength (min 0 t) (max 0 t) S.g ≤ r t

/-- The path conclusion, always obtained by applying section_path. -/
def Chords {f : Density (n+1)} {i : Fin (n+1)} {s e : ℝ}
    (D : Row f i s e) (C : ℝ) : Prop :=
  ∀ a ∈ D.S.I, ∀ b ∈ D.S.I, a ≤ b →
    ∃ P : Joint (Fin n), PathEstimate (D.S.A a) (D.S.A b) (D.S.A ((a+b)/2)) P
      (gap (potential f i) a b) (C*s^2*pathLength a b D.S.g ^ 2)

namespace Row
variable {f : Density (n+1)} {i : Fin (n+1)} {s e C : ℝ}
    (D : Row f i s e)

theorem zero : (0:ℝ) ∈ D.S.I := D.center _ (by norm_num)
include D in
theorem e_nn : 0 ≤ e := (D.nn 0).trans (D.inner _ (by norm_num))

def M (t : ℝ) := bary (D.S.A t)
def slope : V n := D.M (1/2) - D.M (-1/2)
def error (t : ℝ) : V n := (D.M t - D.M 0) - fun j => t * D.slope j

theorem mid (hs : 1 ≤ s) (h : Chords D C) (v : V n) (hv : N v ≤ 1)
    {t u : ℝ} (ht : t ∈ D.S.I) (hu : u ∈ D.S.I) :
    |(L v (D.M t) + L v (D.M u))/2 - L v (D.M ((t+u)/2))| ≤ s*(D.r t+D.r u) := by
  have H (a b : ℝ) (ha : a ∈ D.S.I) (hb : b ∈ D.S.I) (hab : a ≤ b) :
      |(L v (D.M a)+L v (D.M b))/2 - L v (D.M ((a+b)/2))| ≤ s*(D.r a+D.r b) := by
    obtain ⟨P,hp⟩ := h a ha b hb hab
    have hm : (a+b)/2 ∈ D.S.I := D.S.interval.ordConnected.out ha hb
      ⟨by linarith,by linarith⟩
    let Y : V n := (fun j => (D.M a j + D.M b j)/2) - D.M ((a+b)/2)
    have h1 : N Y ^ 2 ≤ (Real.exp (gap (potential f i) a b) - 1)*s^2 :=
      mid_mean hp.endpoints hp.midpoint (by nlinarith) (D.S.cov _ hm)
    have h2 : N Y ≤ s*(D.r a+D.r b) := by
      have h3 := mul_le_mul_of_nonneg_right (D.deficit _ ha _ hb) (sq_nonneg s)
      have h4 := mul_nonneg (show 0 ≤ s by linarith) (add_nonneg (D.nn a) (D.nn b))
      exact le_of_sq_le_sq (by linarith only [h1,h3]) h4
    have he : L v Y = (L v (D.M a)+L v (D.M b))/2 - L v (D.M ((a+b)/2)) := by
      unfold Y
      rw [L_sub]
      congr 1
      simp only [L,← Finset.sum_add_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← he]
    exact (abs_L _ _).trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hv).trans h2)
  rcases le_total t u with hu' | hu'
  · exact H t u ht hu hu'
  rw [add_comm (L v (D.M t)),add_comm t u,add_comm (D.r t)]
  exact H u t hu ht hu'


theorem regression (hs : 1 ≤ s) (h : Chords D C) {t : ℝ} (ht : t ∈ D.S.I) :
    N (D.error t) ≤ 20*s*(e + D.r t) := by
  obtain ⟨v,hv,he⟩ := direction (D.error t)
  let F := fun x => L v (D.M x)
  have h0 : 0 ≤ s := by linarith
  have he0 := D.e_nn
  have hb : ∃ M, ∀ x, |x| ≤ 1/2 → |F x| ≤ M := by
    have hc : Continuous (fun y : Points n => L v (coords y)) :=
      (show Continuous (L v) by unfold L; fun_prop).comp coords_cont
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hc.abs.continuousOn
    refine ⟨M,fun x _ => ?_⟩
    unfold F Row.M
    rw [← L_bary,expect,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hi := test_integrable (D.S.A x) hc
    refine le_trans (integral_mono hi.norm (integrable_const M) ?_) ?_
    · intro y
      simp only [Real.norm_eq_abs]
      exact hM (mem_image_of_mem _ (mem_univ y))
    simp
  have hm (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
      |(F x + F y)/2 - F ((x+y)/2)| ≤ 2*s*e := by
    refine (D.mid hs h v hv (D.center _ hx) (D.center _ hy)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (D.inner _ hx) h0,
      mul_le_mul_of_nonneg_left (D.inner _ hy) h0]
  have hc := @chord_center F _ (by positivity : 0 ≤ 2*s*e) hb hm
  have h1 := abs_le.mp (hc (t:=t/2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [D.inside _ ht]))
  have h2 := abs_le.mp (hc (t:=0) (by norm_num))
  have h3 := abs_le.mp (D.mid hs h v hv ht D.zero)
  rw [add_zero] at h3
  have hm' : L v (fun j => t * D.slope j) = t * L v D.slope := by
    simp only [L, Finset.mul_sum,mul_left_comm (v _) t]
  rw [← he,error,L_sub,L_sub,hm',slope,L_sub]
  unfold F at *
  linarith only [h1.1,h2.2,h3.2,h1.2,h2.1,h3.1,mul_le_mul_of_nonneg_left
    (D.inner 0 (by norm_num)) h0,mul_nonneg h0 (D.nn t)]

end Row
end Diagonal.Paths
