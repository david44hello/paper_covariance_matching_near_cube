-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingShift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

def keep (d : ℝ) (v : V n) := Finset.univ.filter (fun i => |v i| ≤ d)
def trim (d : ℝ) (v : V n) : V n := fun i => if i ∈ keep d v then v i else 0

theorem energy_nn (v : V n) : 0 ≤ energy v := by unfold energy; positivity
theorem energy_sq (v : V n) : Real.sqrt (energy v) ^ 2 = energy v :=
  Real.sq_sqrt (energy_nn v)

theorem trim_le {d : ℝ} (hd : 0 < d) (v : V n) (i : Fin n) : |trim d v i| ≤ d := by
  unfold trim
  split
  next h => exact (Finset.mem_filter.mp h).2
  simpa using hd.le

theorem trim_norm (d : ℝ) (v : V n) : Real.sqrt (energy (trim d v)) ≤ Real.sqrt (energy v) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  unfold trim
  split
  · exact le_rfl
  · simp [sq_nonneg]

theorem trim_cost {d : ℝ} (hd : 0 < d) (v : V n) :
    -diagProj v ≤ Real.sqrt (energy (trim d v)) + energy v / d / Real.sqrt n := by
  have h (i : Fin n) : trim d v i - v i ≤ v i ^ 2 / d := by
    rw [le_div_iff₀ hd]
    by_cases h : |v i| ≤ d
    · simp [trim,keep,h,sq_nonneg]
    simp only [trim,keep,Finset.mem_filter, h,and_false,ite_false,zero_sub]
    calc
      _ ≤ |v i| * d := mul_le_mul_of_nonneg_right (neg_le_abs _) hd.le
      _ ≤ |v i| * |v i| := mul_le_mul_of_nonneg_left (not_le.mp h).le (abs_nonneg _)
      _ = _ := by rw [← sq,sq_abs]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,← Finset.sum_div] at hh
  have ht : -diagProj (trim d v) ≤ Real.sqrt (energy (trim d v)) := by
    by_cases hn : 0 < n
    · rw [← axis_apply,energy_len]
      exact (neg_le_abs _).trans (Linear.dot_bound (axis_unit hn) _)
    simp [diagProj,show n = 0 by omega]
  have hh' := div_le_div_of_nonneg_right hh (Real.sqrt_nonneg n)
  rw [sub_div] at hh'
  unfold diagProj energy at *
  linarith

theorem trim_identity (d : ℝ) (v x y : V n) :
    v ⬝ᵥ mix (keep d v) x y = trim d v ⬝ᵥ y + (v - trim d v) ⬝ᵥ x := by
  rw [dotProduct,dotProduct,dotProduct,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ keep d v <;> simp [trim,mix,hi]

theorem response_trim (d : ℝ) (v : V n) {a : ℝ}
    (h : ∀ s, response (trim d v) s ≤ a) : response v 0 ≤ a := by
  let f := fun x => lap (v ⬝ᵥ x + 0)
  have hf : Good f := good_cont (by unfold f dotProduct; fun_prop)
  obtain ⟨hi,he⟩ := resample (keep d v) hf
  change avg f ≤ a
  rw [← he,← avg_const n a]
  refine avg_mono hi (good_cont continuous_const) fun x _ => ?_
  simp only [f,trim_identity,add_zero]
  exact h _

theorem sqrt_top {N : Dims} (hN : Goes N) :
    Tendsto (fun i => Real.sqrt (N i)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)

theorem response_upper {N : Dims} (hN : Goes N) {b K : ℝ} (hb : 0 < b)
    (v : ∀ i, V (N i)) (hk : ∀ᶠ i in atTop, Real.sqrt (energy (v i)) ≤ K)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, b ≤ -diagProj (v i) + δ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, response (v i) 0 ≤ Phi b + ε := by
  obtain ⟨d,hd,h⟩ := uniform_shift hb K hε
  have hh := (tendsto_const_nhds (x := K^2/d)).div_atTop (sqrt_top hN)
  filter_upwards [hk,hl (d/2) (half_pos hd), hh.eventually (gt_mem_nhds (half_pos hd))]
    with i hi hi' hh'
  apply response_trim d
  intro s
  refine h _ _ _ (trim_le hd _) ((trim_norm _ _).trans hi) ?_
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
  rw [energy_sq] at he
  have hx := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he hd.le)
    (Real.sqrt_nonneg (N i))
  linarith only [trim_cost hd (v i),hi',hh',hx]

def combined (P : Sq n) (I : Finset (Fin n)) := ∑ i ∈ I, off P i
theorem combined_norm (P : Sq n) (I : Finset (Fin n)) :
    Real.sqrt (energy (combined P I)) ≤ total P I := by
  rw [energy_len]
  apply Linear.len_le_of_unit _ (total_nn _ _)
  intro u hu
  change |u ⬝ᵥ (∑ i ∈ I, off P i)| ≤ _
  rw [dotProduct_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Linear.dot_bound hu _).trans (Real.sqrt_le_iff.mpr ⟨row_nn _ _,off_sq P i⟩)

theorem combined_bound (P : Sq n) (I : Finset (Fin n)) :
    shiftMean (Envelope.erase P I) ≤ response (combined P I) 0 := by
  rw [shift_eq,response]
  refine avg_mono (good_cont (by fun_prop)) (good_cont (by unfold dotProduct; fun_prop))
    fun x _ => ?_
  rw [lap,add_zero,combined,sum_dotProduct,Real.exp_le_exp]
  have h := Finset.abs_sum_le_sum_abs (fun i => off P i ⬝ᵥ x) I
  have he : intensity P I x = (∑ i ∈ I, |off P i ⬝ᵥ x|)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_attach I (fun i => L P i x)
  rw [he]
  linarith

end Diagonal.Transition.Crossing
