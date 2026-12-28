-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsReplace
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

variable {f : Density (n+1)} {K : ℝ} {d : V (n+1)}
theorem coord_N (v : V n) (i : Fin n) : |v i| ≤ N v := by
  rw [N,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem N_split (w : V (n+1)) (i : Fin (n+1)) :
    N w ^ 2 = w i ^ 2 + N (i.removeNth w) ^ 2 := by
  rw [N_sq, N_sq, Fin.sum_univ_succAbove (fun j => w j ^ 2) i]
  rfl

theorem global_aux (hf : IsLaw f) (ho : OnCube f) (hK : 0 < K) (hd : Oscillation f d)
    (s : Finset (Fin (n+1))) (w : V (n+1)) (hw : N w ≤ 6) (hs : ∀ j ∉ s, w j = 0) :
    avg f w (cap K) ≤ Real.exp (N w ^ 2 / 6) *
       (1 + Real.exp 6 * K * (∑ j, |w j| * d j)) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have he : w = 0 := funext fun j => hs j (by simp)
    simp [he, avg, L, N, integral_const_mul, hf.mass]
    simpa using (cap_bound hK 0).2.2
  | @insert i s hi ih =>
    let v := i.removeNth w
    have hv : N v ≤ 6 := by
      refine le_trans ?_ hw
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_succAbove (fun j => w j ^ 2) i]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have he : ∀ j ∉ s, embed i v j = 0 := by
      intro j hj
      induction j using i.succAboveCases with
      | x => simp [embed]
      | p j =>
        simp [embed,v,Fin.removeNth]
        exact hs _ (by simp [hj])
    have hh := ih (embed i v) (by simpa) he
    rw [embed_N] at hh
    have ho' := replace_one hf ho hK hd i hv ((coord_N w i).trans hw)
    have hw' : i.insertNth (w i) v = w := by simp [v]
    rw [hw'] at ho'
    have ha : (∑ j, |w j| * d j) =
        |w i| * d i + (∑ j, |embed i v j| * d j) := by
      rw [Fin.sum_univ_succAbove (fun j => |w j| * d j) i,
        Fin.sum_univ_succAbove (fun j => |embed i v j| * d j) i]
      simp [embed,v,Fin.removeNth]
    rw [ha,N_split w i, add_div, Real.exp_add]
    change _ ≤ Real.exp _ * Real.exp (N v ^ 2 / 6) * _
    have hp := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (w i ^ 2 / 6))
    have hg : 1 ≤ Real.exp (w i ^ 2 / 6) * Real.exp (N v ^ 2 / 6) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by positivity)
    linarith only [ho',hp,mul_le_mul_of_nonneg_right hg
      (show 0 ≤ Real.exp 6 * |w i| * (K * d i) by have := (hd i).1; positivity)]

theorem global_cap (hf : IsLaw f) (ho : OnCube f) (hK : 0 < K) (hd : Oscillation f d)
    {w : V (n+1)} (hw : N w ≤ 6) :
    avg f w (cap K) ≤ Real.exp (N w ^ 2 / 6) * (1 + Real.exp 6 * K * (6 * N d)) := by
  have hu := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |w i|) d
  simp only [sq_abs] at hu
  refine (global_aux hf ho hK hd Finset.univ w hw (by simp)).trans ?_
  have he : (∑ j, |w j| * d j) ≤ 6 * N d :=
    hu.trans (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
  gcongr

theorem anchor_error (hf : IsLaw f) (ho : OnCube f) (hK : 0 < K) (hd : Oscillation f d)
    (i : Fin (n+1)) {v : V n} (hv : N v ≤ 6) {t : ℝ} (ht : |t| ≤ 1/2) :
    |2 * profile f i v (cap K) t - avg f (embed i v) (cap K)| ≤ 2 * K * N d := by
  have he := ((hd i).2 v hv _ hK _ (cap_test hK)).2 t ht
  simp only [deviation,line,if_pos (show |t| ≤ 1 by linarith)] at he
  have hx := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (coord_N d i)) hK.le
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,hx]

end Diagonal.Paths
