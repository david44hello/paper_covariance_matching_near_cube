-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderTail
public import Diagonal.CapOrderRows

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Match (insert)
open Linear (box)

abbrev I := Icc (-1:ℝ) 1
abbrev J := (volume : Measure ℝ).restrict I

def side (b : ℝ) : Set (V n) := {x | b < ∑ i, x i}
def cutInt (b : ℝ) (g : Density n) := ∫ x in side b, g x * cube n x
def P (n : ℕ) (b : ℝ) := cutInt b (fun _ : V n => 1)

theorem side_meas (b : ℝ) : MeasurableSet (side (n:=n) b) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem P_eq (n : ℕ) (b : ℝ) : P n b = ∫ x in side b, cube n x := by
  simp [P,cutInt]

theorem P_anti (n : ℕ) : Antitone (P n) := by
  intro a b hab
  rw [P_eq,P_eq]
  exact setIntegral_mono_set (cube_isLaw n).integrable.integrableOn
    (Eventually.of_forall (cube_isLaw n).nonneg)
    (Eventually.of_forall (fun _ h => lt_of_le_of_lt hab h))

theorem cube_neg (x : V n) : cube n (-x) = cube n x := by
  have h : -x ∈ Q n ↔ x ∈ Q n := by simp [Q]
  by_cases h' : x ∈ Q n
  · rw [cube_eq_on h', cube_eq_on (h.mpr h')]
  · rw [cube_off_Q _ h', cube_off_Q _ (mt h.mp h')]

theorem sym_cut (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {g : Density n} (hc : Continuous g) (he : ∀ x, g (-x) = g x) :
    (∫ x in (twoCaps n s)ᶜ, cube n x * g x) =
      2 * cutInt (s * Real.sqrt n) g := by
  let D := side (n:=n) (s * Real.sqrt n)
  let f := D.indicator (fun x => g x * cube n x)
  have hi : Integrable f := (Match.cube_product_int hc).indicator (side_meas _)
  have hneg : Integrable (fun x => f (-x)) := hi.comp_neg
  have hn' : 0 < Real.sqrt n := by positivity
  rw [cutInt, ← integral_indicator (side_meas _), two_mul]
  change _ = (∫ x, f x) + ∫ x, f x
  conv_rhs => rhs; rw [← integral_neg_eq_self f volume]
  rw [← integral_add hi hneg, ← integral_indicator (caps_body n hs).1.1.measurableSet.compl]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hx : -x ∈ D ↔ ∑ i, x i < -(s*Real.sqrt n) := by
    simp [D,side,lt_neg]
  have hy : x ∈ D ↔ s*Real.sqrt n < ∑ i, x i := Iff.rfl
  have hc' : x ∈ (twoCaps n s)ᶜ ↔ ¬ (x ∈ Q n ∧
      -(s*Real.sqrt n) ≤ ∑ i, x i ∧ ∑ i, x i ≤ s*Real.sqrt n) := by
    simp only [mem_compl_iff, twoCaps, mem_inter_iff, mem_ofPred, diagProj, abs_div,
      abs_of_pos hn', div_le_iff₀ hn', abs_le]
  unfold f
  dsimp only
  by_cases h : x ∈ Q n
  · have hp := mul_pos hs hn'
    by_cases h1 : x ∈ D
    · have h2 : -x ∉ D := fun h2 => by linarith [hx.mp h2,hy.mp h1]
      have h3 := hc'.mpr (fun z => (hy.mp h1).not_ge z.2.2)
      rw [indicator_of_mem h3, indicator_of_mem h1, indicator_of_notMem h2]
      ring
    rw [indicator_of_notMem h1]
    by_cases h2 : -x ∈ D
    · have h3 := hc'.mpr (fun z => (hx.mp h2).not_ge z.2.1)
      rw [indicator_of_mem h3, indicator_of_mem h2, he, cube_neg]
      ring
    have h3 : x ∉ (twoCaps n s)ᶜ :=
      fun z => hc'.mp z ⟨h, le_of_not_gt (mt hx.mpr h2), le_of_not_gt (mt hy.mpr h1)⟩
    rw [indicator_of_notMem h3, indicator_of_notMem h2, add_zero]
  · simp [indicator,cube_neg,cube_off_Q x h]

theorem tail_eq (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    tail n s = 2 * P n (s * Real.sqrt n) := by
  rw [← mass_cut hs]
  simpa only [mul_one,P] using sym_cut hn hs
    (g := fun _ => 1) continuous_const (fun _ => rfl)

theorem cube_insert (i : Fin (n+1)) (y : ℝ) (x : V n) :
    cube (n+1) (insert i y x) = box y * cube n x := by
  rw [← Linear.box_prod, Fin.prod_univ_succAbove _ i, ← Linear.box_prod]
  simp [Match.insert]

theorem slice (i : Fin (n+1)) (b : ℝ)
    {g : Density (n+1)} (hg : Continuous g) :
    cutInt b g = (∫ y, cutInt (b-y) (fun x => g (insert i y x)) ∂J) / 2 := by
  let H := (side b).indicator (fun x => g x * cube (n+1) x)
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hi : Integrable (fun z : ℝ × V n => H (insert i z.1 z.2)) (volume.prod volume) :=
    h.integrable_comp_of_integrable ((Match.cube_product_int hg).indicator (side_meas _))
  have he (y : ℝ) (x : V n) : H (insert i y x) =
      (side (b-y)).indicator (fun z => g (insert i y z) * cube n z) x * box y := by
    have hm : insert i y x ∈ side b ↔ x ∈ side (b-y) := by
      change b < (∑ j, insert i y x j) ↔ b-y < ∑ j, x j
      rw [Fin.sum_univ_succAbove _ i]
      simp only [Match.insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      constructor <;> intro hh <;> linarith
    unfold H
    by_cases h' : x ∈ side (b-y)
    · rw [indicator_of_mem (hm.mpr h'),indicator_of_mem h',cube_insert]; ring
    rw [indicator_of_notMem (mt hm.mp h'), indicator_of_notMem h', zero_mul]
  have he' : (∫ x, H x) = ∫ y, ∫ x, H (insert i y x) := by
    rw [← h.integral_comp']
    exact integral_prod _ hi
  rw [cutInt, ← integral_indicator (side_meas _)]
  refine he'.trans ?_
  simp_rw [he, integral_mul_const, integral_indicator (side_meas _)]
  rw [Linear.box_mul (fun y => ∫ x in side (b-y), g (insert i y x) * cube n x),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  unfold cutInt J I
  ring

theorem P_step (n : ℕ) (b : ℝ) :
    P (n+1) b = (∫ y, P n (b-y) ∂J) / 2 :=
  slice 0 b continuous_const

theorem P_window (n : ℕ) (b : ℝ) :
    P (n+1) b = (∫ y in (b-1)..(b+1), P n y) / 2 := by
  rw [P_step, J, I, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]

theorem P_one (x : ℝ) : P 1 x = max (1 - max x (-1)) 0 / 2 := by
  have h0 (t : ℝ) : P 0 t = if t < 0 then 1 else 0 := by
    by_cases ht : t < 0
    · simp [P_eq, side, ht, (cube_isLaw _).mass]
    · simp [P_eq, side, ht]
  have he : (fun y => P 0 (x-y)) = (Ioi x).indicator (fun _ => (1:ℝ)) := by
    ext y
    simp [h0,indicator, sub_neg]
  rw [P_step 0,he, J,I, integral_Icc_eq_integral_Ioc, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  have ha : Ioi x ∩ Ioc (-1:ℝ) 1 = Ioc (max x (-1)) 1 := by
    ext y
    simp [max_lt_iff, and_assoc]
  rw [ha, Real.volume_real_Ioc]

end Diagonal.Transition.CapOrder
