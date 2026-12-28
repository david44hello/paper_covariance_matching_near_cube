-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsSum
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

def row (M : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) : V n :=
  fun j => M i (i.succAbove j)

def project (h : ℝ → ℝ) (u : V n) (x : V n) := ∑ j, u j * h (x j)

def diff (f : Density n) (h : ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  h t - Affinity.average f h i

variable {f : Density (n+1)} {i : Fin (n+1)} {U W : ℝ → ℝ}
    {s e C H : ℝ}

theorem project_cont (hW : Continuous W) (v : V n) : Continuous (project W v) := by
  unfold project; fun_prop

theorem project_lip (hW : Continuous W) (hH : 0 ≤ H)
    (hl : ∀ x y, |W x - W y| ≤ H * |x-y|) {v : V n} (hv : N v ≤ 1) :
    Lip (project W v) H := by
  refine ⟨project_cont hW v,hH,fun x y => ?_⟩
  let w : V n := fun j => W (x j) - W (y j)
  have he : project W v x - project W v y = L v w := by
    simp [project,w,L,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  refine (abs_L _ _).trans ((mul_le_of_le_one_left (nnn w) hv).trans ?_)
  apply le_of_sq_le_sq _ (mul_nonneg hH (nnn _))
  rw [mul_pow,N_sq,N_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have := pow_le_pow_left₀ (abs_nonneg _) (hl (x j) (y j)) 2
  rwa [sq_abs,mul_pow,sq_abs] at this

theorem mixed_diff (hf : IsLaw f) (ho : OnCube f) (hU : Continuous U) (hW : Continuous W)
    (i j : Fin (n+1)) :
    mixed f U W i j = ∫ x, diff f U i (x i) * W (x j) * f x := by
  let a := Affinity.average f U i
  let b := Affinity.average f W j
  have h1 := compact_int hf ho (W := fun x => U (x i) * W (x j)) (by fun_prop)
  have hi := compact_int hf ho (W := fun x => U (x i)) (by fun_prop)
  have hj := compact_int hf ho (W := fun x => W (x j)) (by fun_prop)
  have h2 := (integral_sub h1 (hi.mul_const b))
  have h3 := (integral_sub h1 (hj.mul_const a))
  rw [integral_mul_const] at h2 h3
  have e1 : mixed f U W i j = (∫ x, U (x i)*W (x j)*f x) - a*b := by
    refine Eq.trans ?_ h2
    exact integral_congr_ae (Eventually.of_forall fun x => by unfold b; ring)
  rw [e1,mul_comm a b]
  refine h3.symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x => by unfold a diff; ring)

theorem mixed_swap (hf : IsLaw f) (ho : OnCube f) (hU : Continuous U) (hW : Continuous W)
    (i j : Fin (n+1)) :
    mixed f U W i j = mixed f W U j i := by
  rw [mixed_diff hf ho hU hW]
  exact integral_congr_ae (Eventually.of_forall fun x => by unfold diff; ring)

theorem mixed_id (hf : IsLaw f) (ho : OnCube f) (i j : Fin (n+1)) :
    mixed f id id i j = cov f i j := by
  have hi := compact_int hf ho (W := fun x => x i) (continuous_apply i)
  have h1 := (integral_sub (cross_int hf ho i j) (hi.mul_const (mean f j)))
  rw [integral_mul_const] at h1
  rw [cross_cov hf ho]
  refine Eq.trans ?_ h1
  apply integral_congr_ae
  filter_upwards with x
  simp only [id,Affinity.average,mean]
  ring

theorem mixed_row (hf : IsLaw f) (ho : OnCube f) (hU : Continuous U) (hW : Continuous W)
    (i : Fin (n+1)) (u : V n) (b : ℝ) :
    L u (row (mixed f U W) i) =
      ∫ x, diff f U i (x i) * (project W u (i.removeNth x) - b) * f x := by
  have hc : Continuous (diff f U i) := hU.sub continuous_const
  have h1 : (∫ x, diff f U i (x i)*f x) = 0 := by
    have hi := compact_int hf ho (W := fun x => U (x i)) (by fun_prop)
    simp only [diff,sub_mul]
    rw [integral_sub hi (hf.integrable.const_mul _),integral_const_mul,hf.mass]
    simp [Affinity.average]
  have hi := compact_int hf ho (W := fun x => diff f U i (x i)) (by fun_prop)
  let G := fun (j : Fin n) (x : V (n+1)) =>
    u j * (diff f U i (x i) * W (x (i.succAbove j)) * f x)
  have hg (j) : Integrable (G j) :=
    (compact_int hf ho (W := fun x => diff f U i (x i) * W (x (i.succAbove j))) (by fun_prop)).const_mul _
  have h2 : L u (row (mixed f U W) i) =
      ∫ x, (∑ j, G j x) - b*(diff f U i (x i)*f x) := by
    rw [integral_sub (integrable_finsetSum _ (fun j _ => hg j)) (hi.const_mul _),
      integral_const_mul,h1,mul_zero,sub_zero,integral_finsetSum _ (fun j _ => hg j)]
    simp only [G, L, row,integral_const_mul,mixed_diff hf ho hU hW]
  rw [h2]
  apply integral_congr_ae
  filter_upwards with x
  simp only [project,Fin.removeNth,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,G]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  ring

def BoundedDiff (f : Density (n+1)) (i : Fin (n+1)) (U : ℝ → ℝ) (H : ℝ) :=
  ∀ t, |t| ≤ 1 → |diff f U i t| ≤ H

namespace Row
variable (D : Row f i s e)

def multiplier (U : ℝ → ℝ) :=
  ∫ t in D.S.I, diff f U i t * t * marginal f i t


def BadMass : Prop := (∫ x in {x | x i ∉ D.S.I}, f x) ≤ e^2

def Second (W : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ u : V n, N u ≤ 1 →
    (∫ x, (project W u (i.removeNth x) - D.value 0 (project W u))^2 * f x) ≤ (H*s)^2

end Row
end Diagonal.Paths
