-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsTranspose
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {h : ℝ → ℝ} {s C H : ℝ}
    {e : V (n+1)}

def coeff (H C : ℝ) := 5*H^2*(C+21)

structure Tests (f : Density (n+1)) (s H : ℝ) (e : V (n+1))
    (D : ∀ i, Row f i s (e i)) (h : ℝ → ℝ) : Prop where
  Large : 1 ≤ H
  cont : Continuous h
  lip : ∀ x y, |h x - h y| ≤ H * |x-y|
  identity : ∀ i, BoundedDiff f i id H
  bounded : ∀ i, BoundedDiff f i h H
  bad : ∀ i, (D i).BadMass
  first : ∀ i, (D i).Second id H
  second : ∀ i, (D i).Second h H
  positive : ∀ i, 1/8 ≤ (D i).multiplier h
  translation : ∀ i, (D i).Shift h H

def energy (v : V n) := ∑ j, v j ^ 2

theorem energy_nn (v : V n) : 0 ≤ energy v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matrix_energy (M : Fin (n+1) → Fin (n+1) → ℝ) :
    rows M = ∑ i, N (row M i)^2 := by simp [rows,N_sq,row]

variable {D : ∀ i, Row f i s (e i)}

theorem slopes (hf : IsLaw f) (ho : OnCube f) (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hc : ∀ i, Chords (D i) C) (ht : Tests f s H e D h) :
    (∑ i, N (D i).slope ^ 2) ≤ 1024*(coeff H C*s)^2*energy e := by
  let B := fun i => coeff H C*s*e i
  have h1 (i) : N (D i).slope ^ 2 ≤ 128 * (N (row (mixed f h id) i)^2 + B i ^ 2) := by
    obtain ⟨u,hu,he⟩ := direction (D i).slope
    have hfit := (D i).fit_id hs hC (hc i) hf ho ht.Large (ht.bad i) (ht.first i)
      ht.cont (ht.bounded i) u hu
    rw [he] at hfit
    have hh : N (D i).slope ≤ 8 * (N (row (mixed f h id) i) + B i) := by
      unfold B coeff
      linarith only [(abs_le.mp hfit).1,L_le hu (row (mixed f h id) i),
        mul_le_mul_of_nonneg_left (ht.positive i) (nnn (D i).slope)]
    linarith only [pow_le_pow_left₀ (nnn _) hh 2,
      sq_nonneg (N (row (mixed f h id) i) - B i)]
  have h2 (i) : N (row (mixed f id h) i)^2 ≤
      2*(B i^2) + N (D i).slope ^ 2 / 2048 := by
    have hfit := (D i).fit_h hs hC (hc i) hf ho ht.Large (ht.bad i) (ht.second i)
      (ht.identity i) ht.cont ht.lip (ht.translation i)
    unfold B coeff
    linarith only [pow_le_pow_left₀ (nnn _) hfit 2,
      sq_nonneg (5*H^2*(C+21)*s*e i - N (D i).slope/64)]
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  have ht' : rows (mixed f id h) = rows (mixed f h id) := by
    rw [← rows_transpose (mixed f h id)]
    congr 1
    funext i j
    exact mixed_swap hf ho continuous_id ht.cont _ _
  have hB : (∑ i, B i^2) = (coeff H C*s)^2*energy e := by
    simp only [B,mul_pow,← Finset.mul_sum,energy]
  rw [matrix_energy,matrix_energy] at ht'
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hB] at h3
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,hB] at h4
  linarith only [h3,h4,ht',mul_nonneg (sq_nonneg (coeff H C*s)) (energy_nn e)]


def offCost (H C : ℝ) := (2+2048*H^2)*(coeff H C)^2
def testCost (H C : ℝ) := 12800*(C+21)^2 + 3200*1024*(coeff H C)^2

theorem off_diagonal (hf : IsLaw f) (ho : OnCube f) (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hc : ∀ i, Chords (D i) C) (ht : Tests f s H e D h) :
    rows (fun i j => cov f i j) ≤ offCost H C*s^2*energy e := by
  let B := fun i => coeff H C*s*e i
  have h1 (i) : N (row (mixed f id id) i)^2 ≤ 2*B i^2 + 2*H^2*N (D i).slope^2 := by
    obtain ⟨u,hu,he⟩ := direction (row (mixed f id id) i)
    have hfit := (D i).fit_id hs hC (hc i) hf ho ht.Large (ht.bad i) (ht.first i)
      continuous_id (ht.identity i) u hu
    rw [he] at hfit
    have h2 : L u (D i).slope * (D i).multiplier id ≤ N (D i).slope*H := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((abs_L _ _).trans (mul_le_of_le_one_left (nnn _) hu))
        ((D i).multiplier_id hf ho (ht.identity i)) (abs_nonneg _) (nnn _)
    have hh : N (row (mixed f id id) i) ≤ B i + H * N (D i).slope := by
      unfold B coeff
      linarith only [(abs_le.mp hfit).2,h2]
    linarith only [pow_le_pow_left₀ (nnn _) hh 2,sq_nonneg (B i-H*N (D i).slope)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  have hB : (∑ i, B i^2) = (coeff H C*s)^2*energy e := by
    simp only [B,mul_pow,← Finset.mul_sum,energy]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hB] at hh
  have he : (fun i j => cov f i j) = mixed f id id :=
    funext fun i => funext fun j => (mixed_id hf ho i j).symm
  rw [he,matrix_energy]
  unfold offCost
  linarith only [hh,mul_le_mul_of_nonneg_left (slopes hf ho hs hC hc ht) (sq_nonneg H)]

theorem osc_budget (hf : IsLaw f) (ho : OnCube f) (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hc : ∀ i, Chords (D i) C) (ht : Tests f s H e D h) :
    ∃ d, Oscillation f d ∧ N d ^ 2 ≤ testCost H C*s^2*energy e := by
  let d := fun i => 2 * (D i).budget C
  have hc0 : 0 < C := by linarith
  have hs0 : 0 < s := by linarith
  refine ⟨d, fun i => ⟨?_,fun _ hv _ hk _ hw =>
    (D i).integrated hs hC (hc i) hv hk hw hf ho⟩,?_⟩
  · have := (D i).e_nn
    have := nnn (D i).slope
    unfold d Row.budget
    positivity
  have h1 (i) : d i ^ 2 ≤ (12800*(C+21)^2*s^2)*(e i)^2 + 3200*N (D i).slope^2 := by
    unfold d Row.budget
    linarith only [sq_nonneg (2*(C+21)*s*e i-N (D i).slope)]
  rw [N_sq]
  refine (Finset.sum_le_sum (fun i _ => h1 i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hh := slopes hf ho hs hC hc ht
  unfold testCost
  unfold energy at hh ⊢
  linarith only [hh]

theorem scale_bound {x A E : ℝ} (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hA : 0 ≤ A) (he : 0 ≤ E) (hu : A * E ≤ 1)
    (hx : x ≤ A*s^2*E) (hl : s^2 ≤ H * (1+Real.sqrt x)) :
    s^2 ≤ (2*H)^2 := by
  have h1 : x ≤ s^2 := by linarith only [hx,mul_le_mul_of_nonneg_right hu (sq_nonneg s)]
  have h2 : Real.sqrt x ≤ s :=
    (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq (by linarith : 0 ≤ s)).le
  have h3 : s ≤ 2*H := by
    apply le_of_mul_le_mul_right _ (show 0 < s by linarith)
    linarith only [hl,mul_le_mul_of_nonneg_left (show 1+Real.sqrt x ≤ 2*s by linarith)
      (show 0 ≤ H by linarith)]
  exact pow_le_pow_left₀ (by linarith) h3 _

end Diagonal.Paths
