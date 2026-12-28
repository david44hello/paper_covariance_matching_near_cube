-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsInputs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

variable {f : Density (n+1)} {B κ R : ℝ}

theorem moment_matrix (hf : IsLaw f) (ho : OnCube f) (v : V (n+1)) :
    avg f v (fun x => x^2) = (∑ i, ∑ j, v i*v j*cov f i j) + L v (mean f)^2 := by
  let G := fun i j (x : V (n+1)) => (v i*v j)*(x i*x j*f x)
  have hi (i j) : Integrable (G i j) := (cross_int hf ho i j).const_mul _
  have he (x) : L v x^2*f x = ∑ i, ∑ j, G i j x := by
    rw [sq,L,Finset.sum_mul]
    simp only [Finset.sum_mul,Finset.mul_sum,G]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [avg,he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [integral_finsetSum _ (fun j _ => hi _ j),cross_cov hf ho]
  rw [sq,L,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,G,integral_const_mul,cross]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem op_of_size (hf : IsLaw f) (ho : OnCube f) (hs : Scalar κ)
    (hk : 0 < κ) (hb : 4 ≤ B) (hz : z B f ≤ 1)
    (hR : 0 ≤ R)
    (hsize : 2 + Real.sqrt (rows (fun i j => cov f i j)) ≤ R^2) : Op f R := by
  intro v hv
  let M := fun i j => cov f i j
  let a := fun i => N (row M i)
  have h1 (i) : (∑ j, v i*v j*cov f i j) ≤ v i^2 + N v*(|v i| *a i) := by
    rw [Fin.sum_univ_succAbove _ i]
    apply add_le_add
    · have hc : cov f i i ≤ 1 := by nlinarith [hs _ hf ho i,sq_nonneg (mean f i)]
      rw [← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) hc
    have he : (∑ j, v i*v (i.succAbove j)*cov f i (i.succAbove j)) =
        v i * L (i.removeNth v) (row M i) := by
      simp [L,Finset.mul_sum,Fin.removeNth,row,M,mul_assoc]
    rw [he]
    have hn : N (i.removeNth v) ≤ N v :=
      le_of_sq_le_sq (by linarith only [N_split v i,sq_nonneg (v i)]) (nnn _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_left_comm (N v)]
    exact mul_le_mul_of_nonneg_left
      ((abs_L _ _).trans (mul_le_mul_of_nonneg_right hn (nnn _))) (abs_nonneg _)
  have ha : (∑ i, |v i| *a i) ≤ N v * Real.sqrt (rows M) := by
    rw [matrix_energy]
    simpa only [N,a,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) a
  have hm : L v (mean f)^2 ≤ N v^2 := by
    have hn : N (mean f) ≤ 1 := le_of_sq_le_sq (by
      rw [one_pow]
      exact (mean_sq_le_z hs hk hb hf ho).trans hz) zero_le_one
    have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_L v (mean f)).trans
      (mul_le_of_le_one_right (nnn _) hn)) 2
    rwa [sq_abs] at hh
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← N_sq] at hh
  rw [moment_matrix hf ho]
  have hv2 := pow_le_pow_left₀ (mul_nonneg (nnn v) hR) hv 2
  change 2 + Real.sqrt (rows M) ≤ R^2 at hsize
  linarith only [hm,hh,hv2,mul_le_mul_of_nonneg_left ha (nnn v),
    mul_le_mul_of_nonneg_left hsize (sq_nonneg (N v))]


def scaleR (f : Density (n+1)) :=
  Real.sqrt (2 + Real.sqrt (rows (fun i j => cov f i j)))

/-- The first three fields of Source at the canonical scale. -/
theorem natural_scale (hf : IsLaw f) (ho : OnCube f) (hs : Scalar κ)
    (hk : 0 < κ) (hb : 4 ≤ B) (hz : z B f ≤ 1) {H : ℝ} (hh : 131072 ≤ H) :
    1 ≤ scaleR f ∧ (256*scaleR f)^2 ≤ H*(1+Real.sqrt (rows (fun i j => cov f i j))) ∧
    Op f (scaleR f) := by
  let x := Real.sqrt (rows (fun i j => cov f i j))
  have h0 : 0 ≤ x := Real.sqrt_nonneg _
  have he : scaleR f ^ 2 = 2+x := Real.sq_sqrt (by linarith)
  have hR : 0 ≤ scaleR f := Real.sqrt_nonneg _
  refine ⟨le_of_sq_le_sq (by linarith) hR,?_,op_of_size hf ho hs hk hb hz hR he.ge⟩
  rw [mul_pow,he]
  change _ ≤ H*(1+x)
  linarith only [h0, mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+x by linarith)]

end Diagonal.Paths
