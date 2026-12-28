-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftFibers
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

open Diagonal.Box

theorem box_int (r : ℝ) {F : V k → ℝ} (hc : Continuous F) :
    Integrable (fun y => F y * (box k r).indicator (fun _ => (1:ℝ)) y) := by
  have he : (fun y => F y * (box k r).indicator (fun _ => (1:ℝ)) y) = (box k r).indicator F := by
    ext y
    by_cases h : y ∈ box k r <;> simp [h]
  have hm : IsCompact (box k r) := by
    have h : box k r = Icc (fun _ => -r) (fun _ => r) := by
      ext y
      simp [box,abs_le,Pi.le_def,forall_and]
    rw [h]
    exact isCompact_Icc
  rw [he]
  exact (hc.continuousOn.integrableOn_compact hm).integrable_indicator hm.measurableSet

theorem box_square (r a : ℝ) (v : V k) :
    (∫ y, (a + L v y)^2 * (box k r).indicator (fun _ => (1:ℝ)) y) =
      (a^2 + r^2/3 * ∑ i, v i^2) * (2*max r 0)^k := by
  let F := (box k r).indicator (fun _ => (1:ℝ))
  let T (i : Fin k) (y : V k) := 2*a*v i*(y i*F y)
  let U (i j : Fin k) (y : V k) := (v i*v j)*(y i*y j*F y)
  have hi (i) : Integrable (T i) := (box_int r (continuous_apply i)).const_mul _
  have hj (i j) : Integrable (U i j) :=
    (box_int r (F := fun y => y i*y j) (by fun_prop)).const_mul _
  have h0 : Integrable F := by simpa [F] using box_int (k:=k) r (F:=fun _ => 1) continuous_const
  have he (y : V k) : (a + L v y)^2 * F y =
      a^2*F y + (∑ i, T i y) + ∑ i, ∑ j, U i j y := by
    rw [add_sq,add_mul,add_mul,sq (L v y),L,Finset.sum_mul]
    simp only [Finset.sum_mul,Finset.mul_sum,T,U]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change (∫ y, (a+L v y)^2*F y) = _
  simp_rw [he]
  have hl := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hm (i) := integrable_finsetSum Finset.univ (fun j _ => hj i j)
  erw [integral_add ((h0.const_mul _).add hl) (integrable_finsetSum _ (fun i _ => hm i)),
    integral_add (h0.const_mul _) hl,integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hm i)]
  simp only [integral_finsetSum _ (fun j _ => hj _ j), T,U,F,
    integral_const_mul,box_mass,box_first,box_second,mul_zero,mul_one,
    Finset.sum_const_zero,add_zero,ite_mul,zero_mul,mul_ite,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]
  rw [add_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem fiber_square (P : Potential f) (i : Fin (n+1)) (hk : 0 < k)
    (t : ℝ) (x : V n) (a : ℝ) (v : V k) :
    (∫ y : V k, (a + L v y)^2 * ind P i k t (join n k (x,y))) =
      (a^2 + rad P i k t x ^ 2/3 * ∑ j, v j^2) * (2^k*density P i k t x) := by
  rw [← fiber_mass P i hk t x]
  by_cases hx : base P i k t x
  · simp_rw [ind_eq P i hk hx]
    rw [box_square,box_mass,mul_one]
  simp [ind_zero P i hk hx]

end Diagonal.Paths.Lifting
