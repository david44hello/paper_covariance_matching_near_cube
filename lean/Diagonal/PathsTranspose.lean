-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsFit
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {h U : ℝ → ℝ} {s e C H : ℝ}
namespace Row
variable (D : Row f i s e)

/-- Consequence of one-dimensional total variation at the central
slice and the small translations. The same h is used in both orders. -/
def Shift (h : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ j, ∀ t : ℝ, |t| ≤ 1 →
    |D.value 0 (fun y => h (y j + t*D.slope j)) - D.value 0 (fun y => h (y j))| ≤
      (1/(64*H))*|D.slope j|

theorem value_project (hc : Continuous h) (u v : V n) :
    D.value 0 (fun y => project h u (y+v)) =
      L u (fun j => D.value 0 (fun y => h (y j + v j))) := by
  have hi (j : Fin n) : Continuous (fun x : Points n => h (coords x j + v j)) :=
    hc.comp ((continuous_coordinate j).add continuous_const)
  unfold value expect project L
  simp only [Pi.add_apply]
  rw [integral_finsetSum _ (fun j _ => (test_integrable _ (hi j)).const_mul _)]
  simp only [integral_const_mul]

theorem shift_value (hH : 1 ≤ H) (hc : Continuous h) (hs : D.Shift h H)
    {u : V n} (hu : N u ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    |D.value 0 (fun y => project h u (y+(fun j => t*D.slope j))) -
      D.value 0 (project h u)| ≤ (1/(64*H))*N D.slope := by
  let a := fun j => D.value 0 (fun y => h (y j + t*D.slope j))
  let b := fun j => D.value 0 (fun y => h (y j))
  have h0 : D.value 0 (project h u) = L u b := by
    simpa [b] using D.value_project hc u 0
  rw [D.value_project hc,h0]
  change |L u a - L u b| ≤ _
  rw [← L_sub]
  refine (abs_L _ _).trans ((mul_le_of_le_one_left (nnn _) hu).trans ?_)
  have hH0 : 0 < H := by linarith
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (nnn _))
  rw [mul_pow,N_sq,N_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hs j t ht) 2
  rwa [sq_abs,mul_pow,sq_abs] at h1

theorem value_id (u : V n) (t : ℝ) :
    D.value t (project id u) = L u (D.M t) := L_bary _ _

theorem fit_id (hs : 1 ≤ s) (hC : 1 ≤ C) (hc : Chords D C)
    (hf : IsLaw f) (ho : OnCube f) (hH : 1 ≤ H) (hb : D.BadMass) (hv : D.Second id H)
    (hU : Continuous U) (hu : BoundedDiff f i U H) (v : V n) (hw : N v ≤ 1) :
    |L v (row (mixed f U id) i) - L v D.slope * D.multiplier U| ≤
      (5*H^2*(C+21))*s*e := by
  have h1 := D.mix_bound hs hC hf ho hU continuous_id hu hH hb hv hw
    (b := L v D.slope) (le_refl (0:ℝ))
  simp only [mul_zero,add_zero] at h1
  apply h1
  intro t ht
  have he : L v (D.error t) = D.value t (project id v) - D.value 0 (project id v) -
      L v D.slope*t := by
    rw [D.value_id,D.value_id,error,L_sub,L_sub]
    simp only [L, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← he]
  refine ((abs_L _ _).trans (mul_le_of_le_one_left (nnn _) hw)).trans
    ((D.regression hs hc ht).trans ?_)
  rw [add_comm e]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (D.nn _) D.e_nn)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

theorem fit_h (hs : 1 ≤ s) (hC : 1 ≤ C) (hc : Chords D C)
    (hf : IsLaw f) (ho : OnCube f) (hH : 1 ≤ H) (hb : D.BadMass) (hv : D.Second h H)
    (hu : BoundedDiff f i id H) (hh : Continuous h) (hl : ∀ x y, |h x - h y| ≤ H * |x-y|)
    (ht : D.Shift h H) :
    N (row (mixed f id h) i) ≤ (5*H^2*(C+21))*s*e + N D.slope / 64 := by
  obtain ⟨v,hw,he⟩ := direction (row (mixed f id h) i)
  have hH0 : 0 < H := by linarith
  have he' := D.mix_bound hs hC hf ho continuous_id hh hu hH hb hv hw (b := 0)
    (mul_nonneg (show 0 ≤ 1/(64*H) by positivity) (nnn D.slope))
  simp only [zero_mul,sub_zero,he,abs_of_nonneg (nnn _)] at he'
  rw [show N D.slope / 64 = H * (1/(64*H)*N D.slope) by field_simp]
  apply he'
  intro t h
  have ha := D.compare hs hC hc (project_lip hh hH0.le hl hw) h (fun j => t*D.slope j)
  refine (abs_sub_le _ _ _).trans (add_le_add (ha.trans ?_)
    (D.shift_value hH hh ht hw (D.inside t h).le))
  rw [mul_assoc H]
  apply mul_le_mul_of_nonneg_left _ hH0.le
  have hs0 : 0 ≤ s := by linarith
  have hr := D.regression hs hc h
  unfold error at hr
  linarith only [hr,mul_nonneg hs0 (D.nn t),mul_nonneg hs0 D.e_nn,
    mul_nonneg (mul_nonneg (show 0 ≤ C by linarith) hs0) D.e_nn]

end Row
end Diagonal.Paths
