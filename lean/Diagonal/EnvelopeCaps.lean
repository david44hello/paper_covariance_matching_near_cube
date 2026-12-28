-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopePartition
public import Diagonal.EnvelopeRate
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {n k : ℕ} {u : V n}

theorem dot_cont (u : V n) : Continuous (fun x => u ⬝ᵥ x) := by
  unfold dotProduct
  fun_prop

theorem ae_dot_ne (hu : u ⬝ᵥ u = 1) (t : ℝ) : ∀ᵐ x ∂volume, u ⬝ᵥ x ≠ t := by
  let S : AffineSubspace ℝ (V n) :=
    { carrier := {x | u ⬝ᵥ x = t}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        simp only [mem_ofPred_eq] at *
        simp [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub,
          hx, hy, hz] }
  have hn : S ≠ ⊤ := by
    intro he
    have h₀ : (0 : V n) ∈ S := he.symm ▸ AffineSubspace.mem_top ℝ (V n) 0
    have h₁ : u ∈ S := he.symm ▸ AffineSubspace.mem_top ℝ (V n) u
    change u ⬝ᵥ 0 = t at h₀
    change u ⬝ᵥ u = t at h₁
    simp at h₀
    linarith
  have hm : volume {x | u ⬝ᵥ x = t} = 0 := Measure.addHaar_affineSubspace volume S hn
  simpa [ae_iff] using hm

theorem ae_abs_dot_ne (hu : u ⬝ᵥ u = 1) (t : ℝ) : ∀ᵐ x ∂volume, |u ⬝ᵥ x| ≠ t := by
  filter_upwards [ae_dot_ne hu t, ae_dot_ne hu (-t)] with x h₁ h₂
  rcases le_total 0 (u ⬝ᵥ x) with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact fun he => h₂ (by linarith)

def tail (u : V n) (t : ℝ) := ∫ x in {x | t < |u ⬝ᵥ x|}, cube n x

theorem tail_continuous (hu : u ⬝ᵥ u = 1) : Continuous (tail u) := by
  let E := fun t => {x | t < |u ⬝ᵥ x|}
  have hm (t : ℝ) : MeasurableSet (E t) :=
    measurableSet_lt measurable_const (dot_cont u).abs.measurable
  have he : tail u = fun t => ∫ x, (E t).indicator (cube n) x :=
    funext fun t => (integral_indicator (hm t)).symm
  rw [he, continuous_iff_continuousAt]
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (cube n)
    (Eventually.of_forall fun s => ((cube_isLaw n).integrable.indicator (hm s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => ?_)
    (cube_isLaw n).integrable ?_
  · by_cases hx : x ∈ E s <;> simp [hx, Real.norm_eq_abs, (cube_isLaw n).nonneg x,
      abs_of_nonneg ((cube_isLaw n).nonneg x)]
  · filter_upwards [ae_abs_dot_ne hu t] with x hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [E, h.not_gt, hs.not_gt]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [E, h, hs]

/-- Choose each cap threshold from its exact probability, also allowing a
zero eigenvalue (a vacuous cut). -/
theorem threshold (hu : u ⬝ᵥ u = 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ s : ℝ, 0 < s ∧ tail u s = a := by
  let L := ∑ i, |u i|
  have hz : tail u 0 = 1 := by
    rw [tail, ← integral_indicator (measurableSet_lt measurable_const (dot_cont u).abs.measurable)]
    refine (integral_congr_ae ?_).trans (cube_isLaw n).mass
    filter_upwards [ae_dot_ne hu 0] with x hx
    exact indicator_of_mem (abs_pos.mpr hx) _
  have hL : tail u L = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply cube_off_Q x
    intro hq
    change L < |u ⬝ᵥ x| at hx
    apply not_le.mpr hx
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hq i))
  have hle : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hle (tail_continuous hu).continuousOn
    (show a ∈ Icc (tail u L) (tail u 0) by rw [hL, hz]; exact ⟨ha,ha'.le⟩)
  exact ⟨s, lt_of_le_of_ne hs.1 (by rintro rfl; linarith), he⟩

/-- Intersection of Q with the centered slabs of simultaneous cuts. -/
def cut (U : Matrix (Fin k) (Fin n) ℝ) (s : V k) : Set (V n) :=
  Q n ∩ {x | ∀ j, |U j ⬝ᵥ x| ≤ s j}

theorem cut_body (U : Matrix (Fin k) (Fin n) ℝ) {s : V k} (hs : ∀ i, 0 < s i) :
    SymmetricBody (cut U s) := by
  refine ⟨⟨?_, ?_, ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩⟩, ?_⟩
  · apply (Q_body n).1.inter_right
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (dot_cont _).abs continuous_const
  · intro x hx y hy a b ha hb hab
    refine ⟨(Q_body n).2.1 hx.1 hy.1 ha hb hab, fun i => ?_⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  · have hq : ∀ᶠ x : V n in 𝓝 0, ∀ i, |x i| ≤ 1 := by
      apply eventually_all.mpr
      intro i
      exact ((continuous_apply i).abs.continuousAt.eventually
        (gt_mem_nhds (by simp : |(0 : V n) i| < 1))).mono fun _ hx => hx.le
    have hh : ∀ᶠ x : V n in 𝓝 0, ∀ i, |U i ⬝ᵥ x| ≤ s i := by
      apply eventually_all.mpr
      intro i
      exact ((dot_cont (U i)).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using hs i : |U i ⬝ᵥ (0 : V n)| < s i))).mono fun _ hx => hx.le
    exact hq.and hh
  · intro x
    simp [cut, Q, dotProduct_neg]

theorem sym_center {K : Set (V n)} (h : SymmetricBody K) : Centered (uniform K) := by
  have he (x : V n) : uniform K (-x) = uniform K x := by
    by_cases hx : x ∈ K
    · simp [uniform, hx, (h.2 x).mp hx]
    · simp [uniform, hx, mt (h.2 x).mpr hx]
  funext i
  change (∫ x, x i * uniform K x) = 0
  have hneg := integral_neg_eq_self (fun x : V n => x i * uniform K x) volume
  simp only [he, Pi.neg_apply, neg_mul, integral_neg] at hneg
  linarith

end Envelope
end Diagonal

