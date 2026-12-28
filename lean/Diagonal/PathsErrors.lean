-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsShift
public import Diagonal.PathsProfile
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {s e C K : ℝ} {i : Fin (n+1)}

theorem nnn (v : V n) : 0 ≤ N v := Real.sqrt_nonneg _

theorem test_lip {v : V n} (hv : N v ≤ 6) (hk : 0 < K) {h : ℝ → ℝ} (hh : Test K h) :
    Lip (fun x => h (L v x)) (6*K) := by
  refine ⟨hh.1.comp (show Continuous (L v) by unfold L; fun_prop),by positivity,fun x y => ?_⟩
  refine (hh.2.2 _ _).trans ?_
  rw [← L_sub, mul_comm (6:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_L _ _).trans (mul_le_mul_of_nonneg_right hv (nnn _))) hk.le

theorem profile_range (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (t : ℝ) (v : V n)
    {h : ℝ → ℝ} (hh : Test K h) :
    0 ≤ profile f i v h t ∧ profile f i v h t ≤ K*marginal f i t := by
  have hc := hh.1
  refine ⟨integral_nonneg (fun _ => mul_nonneg (hh.2.1 _).1 (hf.nonneg _)),?_⟩
  unfold profile marginal
  rw [← integral_const_mul]
  apply integral_mono (section_int hf ho i t (by unfold L; fun_prop))
    (section_int hf ho i t continuous_const)
  intro y
  exact mul_le_mul_of_nonneg_right (hh.2.1 _).2 (hf.nonneg _)

namespace Row
variable (D : Row f i s e)

theorem value_eq {t : ℝ} (ht : t ∈ D.S.I) {W : V n → ℝ} (hw : Continuous W) :
    (∫ y, W y * sectionAt f i t y) = marginal f i t * D.value t W := by
  have h := D.S.laws t ht
  unfold value
  rw [h.2 W hw]
  simp only [Affinity.cond, if_neg h.1.ne',← mul_div_assoc,integral_div,mul_div_cancel₀ _ h.1.ne']

theorem drift (hs : 1 ≤ s) (h : Chords D C) {t : ℝ} (ht : t ∈ D.S.I) :
    N (D.M t-D.M 0) ≤ 20*s*(e+D.r t)+N D.slope := by
  obtain ⟨v,hv,he⟩ := direction (D.M t - D.M 0)
  let u : V n := fun j => t*D.slope j
  have hu : N u ≤ N D.slope := by
    unfold u
    rw [N_mult]
    exact mul_le_of_le_one_left (nnn _) (D.inside t ht).le
  have h1 := (L_le hv (D.error t)).trans (D.regression hs h ht)
  rw [error,L_sub,he] at h1
  linarith only [h1,(L_le hv u).trans hu]

def bound (C t : ℝ) := 20*((C+21)*s*(D.r t+e)+N D.slope)
def budget (C : ℝ) := 20*((C+21)*s*(e+e)+N D.slope)

theorem bound_nn (hs : 1 ≤ s) (hC : 1 ≤ C) (t : ℝ) :
    3*D.r t ≤ D.bound C t := by
  have h0 : 1 ≤ (C+21)*s := by nlinarith
  unfold bound
  linarith only [mul_le_mul_of_nonneg_right h0 (add_nonneg (D.nn t) D.e_nn),
    D.nn t,D.e_nn,nnn D.slope]

theorem row_test (hs : 1 ≤ s) (hC : 1 ≤ C) (h : Chords D C)
    {v : V n} (hv : N v ≤ 6) (hk : 0 < K) {H : ℝ → ℝ} (hh : Test K H)
    (hf : IsLaw f) (ho : OnCube f) {t : ℝ} (ht : |t| < 1) :
    |profile f i v H t - line t * D.value 0 (fun y => H (L v y))| ≤
      K * (line t * D.bound C t) := by
  let F := fun y => H (L v y)
  have hF : Lip F (6*K) := test_lip hv hk hh
  have h0 : 0 ≤ D.value 0 F ∧ D.value 0 F ≤ K := by
    have hp := profile_range hf ho i 0 v hh
    have he : profile f i v H 0 = marginal f i 0 * D.value 0 F := D.value_eq D.zero hF.1
    have hm := (D.S.laws 0 D.zero).1
    rw [he,mul_comm (marginal f i 0)] at hp
    exact ⟨nonneg_of_mul_nonneg_left hp.1 hm, le_of_mul_le_mul_right hp.2 hm⟩
  change |profile f i v H t - line t * D.value 0 F| ≤ _
  rw [line,if_pos ht.le]
  have hu := D.upper t ht
  have h1 := D.bound_nn hs hC t
  by_cases hi : t ∈ D.S.I
  · have he : profile f i v H t = marginal f i t * D.value t F := D.value_eq hi hF.1
    have ha := D.compare hs hC h hF hi 0
    simp only [sub_zero,add_zero] at ha
    have hb := D.drift hs h hi
    have hc : (D.r t + 12*(C*s*D.r t + N (D.M t-D.M 0))) ≤ D.bound C t := by
      have hn : 0 ≤ s := by linarith
      have hc : 0 ≤ C := by linarith
      unfold bound
      linarith only [hb,nnn D.slope,D.nn t,
        mul_nonneg (mul_nonneg hc hn) (D.nn t), mul_nonneg (mul_nonneg hc hn) D.e_nn,
        mul_nonneg hn D.e_nn,mul_le_mul_of_nonneg_right hs (D.nn t)]
    have hm := marginal_nonneg hf i t
    have hd := mul_le_mul ha hu hm ((abs_nonneg _).trans ha)
    have hx := mul_le_mul (D.shift t ht) h0.2 h0.1 (D.nn t)
    rw [he,abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hc hk.le,hx,hd,
      mul_le_mul_of_nonneg_right (le_abs_self (2*marginal f i t - 1)) h0.1,
      mul_le_mul_of_nonneg_right (neg_le_abs (2*marginal f i t - 1)) h0.1,
      mul_le_mul_of_nonneg_right (le_abs_self (D.value t F - D.value 0 F)) hm,
      mul_le_mul_of_nonneg_right (neg_le_abs (D.value t F - D.value 0 F)) hm]
  have hle := (profile_range hf ho i t v hh)
  have hb : 3 ≤ D.bound C t := by linarith [D.outside t ht hi]
  rw [abs_le]
  constructor <;> linarith only [hle.1,hle.2,h0.1,h0.2,hk,mul_le_mul_of_nonneg_left hu hk.le,
    mul_le_mul_of_nonneg_left hb hk.le]

end Row
end Diagonal.Paths
