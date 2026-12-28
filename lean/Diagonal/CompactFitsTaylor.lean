-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsMoments
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

open scoped ContDiff

/-- Pointwise Taylor error on the original coordinate interval. -/
def Taylor (h : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1,
    |(h x+h y)/2-h ((x+y)/2)| ≤ K * (x-y)^2

theorem affine_test : Taylor id 0 := by
  intro x _ y _
  simp

theorem taylor_exists (ht : ContDiff ℝ ∞ h) : ∃ K : ℝ, 1 ≤ K ∧ Taylor h K := by
  have hc := ht.continuous_deriv (by simp)
  have hd := ht.differentiable (by simp)
  have hd' : ContDiff ℝ 1 (deriv h) := ContDiff.deriv' (ht.of_le (by simp))
  have hc' := hd'.continuous_deriv (by norm_num)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc'.continuousOn
  let K := max 1 M
  have hk : 1 ≤ K := le_max_left _ _
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  have hl {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
      |deriv h x - deriv h y| ≤ K * |x-y| := by
    have hv := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := deriv h) (fun z _ => hd'.differentiable (by norm_num) z)
      (fun z hz => (hM z hz).trans (le_max_right 1 M)) hx hy
    simpa only [Real.norm_eq_abs,abs_sub_comm] using hv
  have aux {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hxy : x < y) :
      |(h x+h y)/2-h ((x+y)/2)| ≤ K * (x-y)^2 := by
    let m := (x+y)/2
    have h1 : x < m := by unfold m; linarith
    have h2 : m < y := by unfold m; linarith
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope h h1 ht.continuous.continuousOn hd.differentiableOn
    obtain ⟨v,hv,he'⟩ := exists_deriv_eq_slope h h2 ht.continuous.continuousOn hd.differentiableOn
    have hl' := hl (x := v) (y := u)
      ⟨by linarith [hx.1,hv.1],by linarith [hy.2,hv.2]⟩
      ⟨by linarith [hx.1,hu.1],by linarith [hy.2,hu.2]⟩
    rw [abs_of_pos (by linarith [hv.1,hu.2] : 0 < v-u)] at hl'
    have he1 := (eq_div_iff (sub_pos.mpr h1).ne').mp he
    have he2 := (eq_div_iff (sub_pos.mpr h2).ne').mp he'
    have h3 : (h x+h y)/2-h ((x+y)/2) = (deriv h v - deriv h u)*((y-x)/4) := by
      unfold m at he1 he2
      linarith only [he1,he2]
    rw [h3,abs_mul,abs_of_pos (by linarith : 0 < (y-x)/4)]
    have h4 := hl'.trans (mul_le_mul_of_nonneg_left
      (show v-u ≤ y-x by linarith [hu.1,hv.2]) hk0)
    linarith only [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ (y-x)/4),
      mul_nonneg hk0 (sq_nonneg (x-y))]
  refine ⟨K,hk,?_⟩
  intro x hx y hy
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · exact aux hx hy hxy
  · simp [show ∀ x : ℝ, (x+x)/2 = x by intro x; ring]
  rw [add_comm (h x),add_comm x,sub_sq_comm]
  exact aux hy hx hxy

def obs (h : ℝ → ℝ) (v : V n) (x : Points n) := project h v (coords x)

theorem obs_cont (hh : Continuous h) (v : V n) : Continuous (obs h v) :=
  (project_cont hh v).comp coords_cont

def Moment4 (A : Law (Fin n)) (h : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ v : V n, N v ≤ 1 → expect A
    (fun x => (obs h v x - expect A (obs h v)) ^ 4) ≤ K

theorem midpoint_obs (hh : Continuous h) (ht : Taylor h H)
    {A B : Law (Fin n)} {P : Joint (Fin n)} (hp : Couples P A B)
    {v : V n} (hv : N v ≤ 1) :
    |(expect A (obs h v)+expect B (obs h v))/2 -
      expect P (fun z => obs h v (Paths.Transport.mid z))| ≤ H * rawCost P := by
  let F := obs h v
  let G := fun z : Points n × Points n => (F z.1+F z.2)/2-F (Paths.Transport.mid z)
  have hc := obs_cont hh v
  have h1 : expect P G = (expect A F+expect B F)/2 -
      expect P (fun z => F (Paths.Transport.mid z)) := by
    rw [← (hp F hc).1,← (hp F hc).2]
    have hl := test_integrable P (hc.comp continuous_fst)
    have hr := test_integrable P (hc.comp continuous_snd)
    unfold expect G F
    erw [integral_sub ((hl.add hr).div_const 2) (test_integrable P (hc.comp continuous_mid)),
      integral_div, integral_add hl hr]
    rfl
  have h2 : Continuous G :=
    (((hc.comp continuous_fst).add (hc.comp continuous_snd)).div_const 2).sub
      (hc.comp continuous_mid)
  change |(expect A F+expect B F)/2 - expect P (fun z => F (Paths.Transport.mid z))| ≤ _
  rw [← h1]
  unfold expect rawCost
  rw [expect,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (test_integrable P h2.abs)
    ((test_integrable P (continuous_finsetSum _ fun j _ =>
      (continuous_displacement j).pow 2)).const_mul _) ?_)
  intro z
  have hg : G z = ∑ j, v j * ((h (coordinate j z.1)+h (coordinate j z.2))/2 -
      h ((coordinate j z.1+coordinate j z.2)/2)) := by
    simp only [G,F,obs,project,coords,Paths.Transport.mid,coordinate,
      ← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change |G z| ≤ H * _
  rw [hg,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le hv j)).trans
    (ht _ (z.1 j).property _ (z.2 j).property)

end Diagonal.CompactFits

