-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.BlockLimitLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open ProbabilityTheory Matrix
namespace Diagonal.Envelope
open scoped Matrix.Norms.Frobenius

namespace BlockLimit
open Transition.Crossing
variable {n k : ℕ} {b : ℝ}

theorem energy_eq (v : V n) : energy v = v ⬝ᵥ v := by simp only [energy, dotProduct, sq]

theorem energy_U {B : Blocks n k} (h : ∀ j, (B.J j).Nonempty) (t : V k) :
    energy (B.U *ᵥ t) = energy t := by
  rw [energy_eq, energy_eq, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    Blocks.orthonormal h, one_mulVec]

variable {N : Dims} {B : ∀ i, Blocks (N i) k} {q : V k}

theorem blocks_nonempty (hq : ∀ j, 0 < q j) (h : Proportions B q) :
    ∀ᶠ i in atTop, ∀ j, ((B i).J j).Nonempty := by
  apply eventually_all.mpr
  intro j
  filter_upwards [(h j).eventually (lt_mem_nhds (hq j))] with i hi
  by_contra he
  simp [Blocks.propn, Finset.not_nonempty_iff_eq_empty.mp he] at hi

/-- The largest coefficient vanishes for each fixed linear test. -/
theorem small_U (hN : Goes N) (hq : ∀ j, 0 < q j) (h : Proportions B q) (t : V k) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ i j, |((B i).U *ᵥ t) j| ≤ d i := by
  have hc (j : Fin k) : Tendsto (fun i => (((B i).J j).card : ℝ)) atTop atTop := by
    refine ((h j).pos_mul_atTop (hq j) (tendsto_natCast_atTop_atTop.comp hN)).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ (by positivity : (N i : ℝ) ≠ 0)
  let a (i : ℕ) (j : Fin k) := (Real.sqrt ((B i).J j).card)⁻¹ * |t j|
  have ha (j : Fin k) : Tendsto (fun i => a i j) atTop (𝓝 0) := by
    simpa only [a, Function.comp_apply, Pi.inv_apply, zero_mul] using
      (Real.tendsto_sqrt_atTop.comp (hc j)).inv_tendsto_atTop.mul_const |t j|
  refine ⟨fun i => ∑ j, a i j, ?_, fun i j => ?_⟩
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ha j)
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  by_cases hj : j ∈ (B i).J l
  · simp [a, Blocks.U, hj, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp only [a, Blocks.U, of_apply, ite_eq_right hj, zero_mul, abs_zero]
    positivity

/-- The standardized sums on disjoint blocks converge jointly to independent
standard Gaussians, whether or not the blocks exhaust the coordinates. -/
theorem block_law (hN : Goes N) (hq : ∀ j, 0 < q j) (h : Proportions B q) :
    Tendsto (fun i => law (B i).Uᵀ) atTop (𝓝 (normal k)) := by
  apply tendsto_iff.mpr
  intro t
  obtain ⟨d,hd,hu⟩ := small_U hN hq h t
  have he : (Real.sqrt (energy t))^2 = energy t :=
    Real.sq_sqrt (by unfold energy; positivity)
  have hv : Tendsto (fun i => energy ((B i).U *ᵥ t)) atTop
      (𝓝 ((Real.sqrt (energy t))^2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [blocks_nonempty hq h] with i hi
    exact he.trans (energy_U hi t).symm
  have ht := central_limit (N := N) (fun i => (B i).U *ᵥ t) hd
    (Eventually.of_forall hu) hv
  have hp := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp ht (Real.sqrt 3)
  rw [char_gauss, he, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    show -(energy t * 3) / 6 = -(energy t) / 2 by ring] at hp
  simp only [φ_law, vecMul_transpose, φ_normal]
  exact hp

theorem abs_U (B : Blocks n k) (y : V k) :
    ∑ j, |(B.U *ᵥ y) j| = ∑ i, Real.sqrt (B.J i).card * |y i| := by
  have hj (i : Fin k) (j : Fin n) (h : j ∈ B.J i) :
      (B.U *ᵥ y) j = (Real.sqrt (B.J i).card)⁻¹ * y i := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [Blocks.U, h]
    · intro l _ hl
      have hn : j ∉ B.J l := Finset.disjoint_left.mp (B.disjoint hl.symm) h
      simp [Blocks.U, hn]
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion B.J)) (by
    intro j _ hj'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hj'
    simp [mulVec, dotProduct, Blocks.U, hj']),
    Finset.sum_biUnion (fun _ _ _ _ hij => B.disjoint hij)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (fun j h => congrArg abs (hj i j h)), Finset.sum_const,
    nsmul_eq_mul, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  rcases (B.J i).eq_empty_or_nonempty with hi|hi
  · simp [hi]
  have hp : 0 < ((B.J i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hi
  rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hp).ne' |>.mpr (Real.mul_self_sqrt hp.le).symm]

theorem shift_eq (hb : 0 ≤ b) (B : Blocks n k) (A : Sq k) :
    shiftMean ((-b / Real.sqrt n) • B.lift A) =
      ∫ y, kernel16 b B.propn (A *ᵥ y) ∂(law B.Uᵀ : Measure (V k)) := by
  have hc : Continuous (fun y => kernel16 b B.propn (A *ᵥ y)) :=
    (kernel_continuous b B.propn).comp (mulVec_cont A)
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map
    (sample_cont _).measurable.aemeasurable hc.aestronglyMeasurable, int_μ, shiftMean]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, shifts, Blocks.lift, smul_mulVec, ← mulVec_mulVec, Pi.smul_apply,
    abs_mul, abs_div, abs_neg, abs_of_nonneg hb, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Finset.mul_sum, abs_U, kernel16, sample, mulVec_smul]
  congr 2
  simp only [Blocks.propn, Real.sqrt_div (Nat.cast_nonneg _), Finset.mul_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : n = 0
  · simp [hn]
  field_simp

end BlockLimit

/-- §16, lower bound. The block CLT applies also to the retained part of a compression. -/
theorem block_clt {b : ℝ} (hb : 0 ≤ b) : BlockCLT b := by
  intro N hN k B q A hq h
  simp_rw [BlockLimit.shift_eq hb]
  exact BlockLimit.test_tendsto hb (tendsto_pi_nhds.mpr h)
    (BlockLimit.block_law hN hq h) A

end Diagonal.Envelope
