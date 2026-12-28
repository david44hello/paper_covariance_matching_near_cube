-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingSum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

variable (P : Sq n) (I : Finset (Fin n))

def viol (x : V n) := Finset.univ.filter (fun i : I => 1 < |x i + P i ⬝ᵥ x|)
def count (x : V n) := (viol P I x).card
def intensity (x : V n) := ∑ i : I, L P i x

@[fun_prop] theorem intensity_cont : Continuous (intensity P I) := by
  unfold intensity; fun_prop

theorem intensity_nn (x : V n) : 0 ≤ intensity P I x :=
  Finset.sum_nonneg fun _ _ => L_nn _ _ _

theorem intensity_eq (x : V n) : intensity P I x = shifts (Envelope.erase P I) x / 2 := by
  have he (i : Fin n) : (Envelope.erase P I *ᵥ x) i =
      if i ∈ I then off P i ⬝ᵥ x else 0 := by
    by_cases hi : i ∈ I
    · simp only [mulVec,dotProduct,Envelope.erase,of_apply,hi,true_and,ite_true,off,ite_not]
    · simp [mulVec,dotProduct,Envelope.erase,hi]
  unfold shifts
  simp_rw [he,apply_ite abs,abs_zero,← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_div]
  exact Finset.sum_attach I (fun i => L P i x)

theorem powers (x : V n) (k : ℕ) :
    intensity P I x ^ k = ∑ a : Fin k → I, target P (pick I a) x := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k => I) (fun _ i => L P i x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

open scoped Classical in
def sel (a : Fin k → I) (x : V n) :=
    if Function.Injective (pick I a) then joint P (pick I a) x else 0

theorem falling (x : V n) (k : ℕ) :
    ((count P I x).descFactorial k : ℝ) = ∑ a : Fin k → I, sel P I a x := by
  classical
  let S := viol P I x
  let p := fun a : Fin k → I => Function.Injective (pick I a) ∧ ∀ i, a i ∈ S
  have he (a : Fin k → I) : sel P I a x = if p a then (1:ℝ) else 0 := by
    by_cases hp : p a
    · rw [sel,ite_eq_left hp.1,ite_eq_left hp,joint]
      refine Finset.prod_eq_one fun i _ => ?_
      exact ite_eq_left (Finset.mem_filter.mp (hp.2 i)).2
    rw [ite_eq_right hp,sel]
    split
    next ha =>
      have h : ¬∀ i, a i ∈ S := fun h => hp ⟨ha,h⟩
      obtain ⟨i,hi⟩ := not_forall.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact ite_eq_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rfl
  simp_rw [he, Finset.sum_boole]
  have hcard : Fintype.card (Fin k ↪ ↥S) =
      (Finset.univ.filter p).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun b _ i => (b i).val) ?_ ?_ ?_
    · intro b _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,fun i => (b i).property⟩
      exact fun i j h => b.injective (Subtype.ext (Subtype.ext h))
    · intro b _ c _ h
      exact Function.Embedding.ext fun i => Subtype.ext (congrFun h i)
    · intro a ha
      obtain ⟨hin,hmem⟩ := (Finset.mem_filter.mp ha).2
      let b : Fin k ↪ ↥S := ⟨fun i => ⟨a i,hmem i⟩,fun i j h =>
        hin (congrArg (fun t : ↥S => (t.val : Fin n)) h)⟩
      exact ⟨b,Finset.mem_univ _,rfl⟩
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe] at hcard
  exact congrArg Nat.cast hcard

theorem sel_good (a : Fin k → I) : Good (sel P I a) := by
  unfold sel
  split
  · exact joint_good _ _
  · exact good_cont continuous_const

theorem falling_good (k : ℕ) :
    Good (fun x => ((count P I x).descFactorial k : ℝ)) := by
  simp only [falling,Good,Finset.sum_mul]
  exact integrable_finsetSum _ fun a _ => sel_good _ _ _

theorem factorial_error (k : ℕ) {K : ℝ} (hK : total P I ≤ K) :
    |avg (fun x => ((count P I x).descFactorial k : ℝ)) -
      avg (fun x => intensity P I x ^ k)| ≤
      budget k K (diagSum P I) (squares P I) * C k := by
  have hs (a : Fin k → I) : avg (sel P I a) = factorialTerm P (pick I a) := by
    unfold sel factorialTerm
    split
    · rfl
    · exact avg_const _ _
  simp only [falling,powers]
  rw [avg_sum _ _ (fun a _ => sel_good P I a),
    avg_sum _ (fun a => target P (pick I a)) (fun a _ => good_cont (target_cont _ _)),
    ← Finset.sum_sub_distrib]
  simp_rw [hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun a _ => tuple_error P (pick I a))).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_bound P I k hK) C_nn

theorem intensity_exp {K : ℝ} (hK : total P I ≤ K) :
    avg (fun x => Real.exp (2 * intensity P I x)) ≤ 2 * Real.exp ((2*K)^2/2) := by
  have h := mgf_sum P (fun i : I => i.val) (fun i => 2 * rowLen P i)
    (fun i => mul_nonneg (by norm_num) (row_nn _ _)) (K := 2*K) (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_attach I (rowLen P)).le.trans hK) (by norm_num))
  simp only [mul_assoc, mul_comm (rowLen P _) (U P _ _), U_mul, ← Finset.mul_sum] at h
  exact h

section Limits
variable {N : Dims} {R : ∀ i, Sq (N i)} {J : ∀ i, Finset (Fin (N i))}

theorem squares_zero (hr : Regular (N := N) R J) :
    Tendsto (fun i => squares (R i) (J i)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hr.1
  have hk : 0 ≤ K := by
    obtain ⟨i,hi⟩ := hK.exists
    exact (total_nn _ _).trans hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (K + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hr.2.1 δ hd,hK] with i hi h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (squares_nn _ _)]
  calc
    _ ≤ ∑ j ∈ J i, δ * rowLen (R i) j := Finset.sum_le_sum fun j hj => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hi j hj) (row_nn _ _)
    _ ≤ δ * K := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h hd.le
    _ < δ * (K+1) := mul_lt_mul_of_pos_left (lt_add_one K) hd
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- The fixed-order comparison of descending factorial moments in §14. -/
theorem factorial_moments (hr : Regular (N := N) R J) (k : ℕ) :
    Tendsto (fun i => avg (fun x => ((count (R i) (J i) x).descFactorial k : ℝ)) -
      avg (fun x => intensity (R i) (J i) x ^ k)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hr.1
  have h : Tendsto (fun i => budget k K (diagSum (R i) (J i)) (squares (R i) (J i)) * C k)
      atTop (𝓝 0) := by
    have hd : Tendsto (fun i => diagSum (R i) (J i)) atTop (𝓝 0) := hr.2.2
    have hc : Continuous (fun p : ℝ × ℝ => budget k K p.1 p.2 * C k) := by
      unfold budget; fun_prop
    simpa [Function.comp_def,budget] using
      (hc.tendsto (0,0)).comp (hd.prodMk_nhds (squares_zero hr))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (hK.mono fun i hi => factorial_error _ _ k hi) h

end Limits

end Diagonal.Transition.Crossing
