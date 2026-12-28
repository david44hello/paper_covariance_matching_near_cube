-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsShape
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

def curve (f : Density (n+1)) (i : Fin (n+1)) (h : ℝ → ℝ) (t : ℝ) : V n :=
  Affinity.average (Affinity.cond f i t) h

def tilt (G : ℝ → V n) := G (1/2) - G (-1/2)
def remainder (G : ℝ → V n) (t : ℝ) := (G t - G 0) - fun j => t * tilt G j

def dev (G : ℝ → V n) (v : V n) (x y : ℝ) :=
  (L v (G x) + L v (G y))/2 - L v (G ((x+y)/2))

theorem dev_symm (G : ℝ → V n) (v : V n) (x y : ℝ) : dev G v x y = dev G v y x := by
  unfold dev; rw [add_comm (L _ _),add_comm x]

/-- The single chord between t and zero reduces the outside error
to the central comparison on [-1/2,1/2]. -/
theorem anchored {G : ℝ → V n} {t I J : ℝ} (ht : t ∈ unit)
    (hb : ∀ v, ∃ M : ℝ, ∀ x ∈ half, |L v (G x)| ≤ M)
    (hm : ∀ v, N v ≤ 1 → ∀ x ∈ half, ∀ y ∈ half, dev G v x y ^ 2 ≤ I)
    (ho : ∀ v, N v ≤ 1 → dev G v t 0 ^ 2 ≤ J) :
    N (remainder G t)^2 ≤ 400*I + 8*J := by
  obtain ⟨v,hv,he⟩ := direction (remainder G t)
  let F := fun x => L v (G x)
  have h0 : (0:ℝ) ∈ half := ⟨by norm_num,by norm_num⟩
  have hi := (sq_nonneg _).trans (hm v hv 0 h0 0 h0)
  have hh := (sq_nonneg _).trans (ho v hv)
  have h1 (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
      |(F x+F y)/2 - F ((x+y)/2)| ≤ Real.sqrt I := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hm v hv x (abs_le.mp hx) y (abs_le.mp hy))
  obtain ⟨M,hM⟩ := hb v
  have hc := @chord_center F _ (Real.sqrt_nonneg I)
    ⟨M,fun x hx => hM x (abs_le.mp hx)⟩ h1
  have h2 := abs_le.mp (hc (t := t/2) (abs_le.mpr (half_arg ht)))
  have h3 := abs_le.mp (hc (t := 0) (by norm_num))
  have h4 := abs_le.mp (show |dev G v t 0| ≤ Real.sqrt J by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (ho v hv))
  have h5 : L v (fun j => t * tilt G j) = t * L v (tilt G) := by
    simp only [L,Finset.mul_sum,mul_left_comm (v _) t]
  have hn : N (remainder G t) ≤ 12 * Real.sqrt I + 2 * Real.sqrt J := by
    rw [← he,remainder,L_sub,L_sub,h5,tilt,L_sub]
    unfold F at h2 h3
    simp only [dev,add_zero] at h4
    linarith only [h2.2,h3.1,h4.2,Real.sqrt_nonneg I]
  have h6 := pow_le_pow_left₀ (nnn _) hn 2
  linarith only [h6,Real.sq_sqrt hi,Real.sq_sqrt hh,
    sq_nonneg (12*Real.sqrt I - 2*Real.sqrt J),hi]

theorem gap_vector {G : ℝ → V n} {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) :
    N (G x - G y)^2 ≤ 12 * N (tilt G)^2 +
      3 * (N (remainder G x)^2 + N (remainder G y)^2) := by
  have h (j : Fin n) : (G x j - G y j)^2 ≤ 12 * tilt G j ^ 2 +
      3 * (remainder G x j ^ 2 + remainder G y j ^ 2) := by
    have e : G x j - G y j =
        (x-y)*tilt G j + remainder G x j - remainder G y j := by
      simp only [remainder,Pi.sub_apply]
      ring
    rw [e]
    have hb : (x-y)^2 ≤ 4 := by
      nlinarith [hx.1,hx.2,hy.1,hy.2, mul_nonneg
        (show 0 ≤ 2-(x-y) by linarith [hx.2,hy.1])
        (show 0 ≤ 2+(x-y) by linarith [hx.1,hy.2])]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (tilt G j)),
      sq_nonneg ((x-y)*tilt G j - remainder G x j),
      sq_nonneg ((x-y)*tilt G j + remainder G y j),
      sq_nonneg (remainder G x j + remainder G y j)]
  simpa only [N_sq,Pi.sub_apply,Finset.sum_add_distrib,← Finset.mul_sum] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

end Diagonal.CompactFits

