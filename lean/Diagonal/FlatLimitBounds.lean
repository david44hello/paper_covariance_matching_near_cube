-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ} {P : LawOn n} {B ρ : ℝ} {D : ℕ → Block n}

lemma cube_event {S : Set (V n)} (hs : S ⊆ Q n) (hm : MeasurableSet S) :
    (μ (refLaw n).prob).real S = volume.real S * ht n := by
  rw [(refLaw n).event hm]
  refine Eq.trans (setIntegral_congr_fun hm (g := fun _ => ht n) ?_) ?_
  · intro x hx
    exact indicator_of_mem (hs hx) (fun _ => ht n)
  rw [setIntegral_const,smul_eq_mul]

lemma eventually_high (h : Regime B ρ D) (hw : Weak D P) {S : Set (V n)}
    (ho : IsOpen S) (hs : S ⊆ Q n) (hp : 0 < volume.real S)
    {L : ℝ} (hL : 0 < L) (hL' : L < ht n) :
    ∀ᶠ m in atTop, ∃ x ∈ S, L ≤ (D m).f x := by
  have h₁ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw.tend ho
  have h₂ : ENNReal.ofReal (volume.real S * L) < μ P S := by
    rw [cube_limit h hw,ENNReal.ofReal_lt_iff_lt_toReal (mul_pos hp hL).le (measure_ne_top _ _),
      ← Measure.real_def,cube_event hs ho.measurableSet]
    exact mul_lt_mul_of_pos_left hL' hp
  filter_upwards [eventually_lt_of_lt_liminf (h₂.trans_le h₁)] with m hm
  have hh := (ENNReal.ofReal_lt_iff_lt_toReal (mul_pos hp hL).le
    (measure_ne_top (μ (D m).prob) S)).mp hm
  rw [← Measure.real_def,(D m).event ho.measurableSet] at hh
  by_contra! hn
  have hi := setIntegral_mono_on (D m).law.integrable.integrableOn
    (integrableOn_const (C := L) (measure_ne_top_of_subset hs (Q_body _).1.measure_lt_top.ne))
    ho.measurableSet (fun x hx => (hn x hx).le)
  rw [setIntegral_const,smul_eq_mul] at hi
  exact (not_lt_of_ge hi) hh

lemma eventually_low (h : Regime B ρ D) (hw : Weak D P) {S : Set (V n)}
    (ho : IsClosed S) (hs : S ⊆ Q n) (hp : 0 < volume.real S)
    {L : ℝ} (hL : ht n < L) :
    ∀ᶠ m in atTop, ∃ x ∈ S, (D m).f x < L := by
  have h₁ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw.tend ho
  have h₂ : μ P S < ENNReal.ofReal (volume.real S * L) := by
    rw [cube_limit h hw,ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _),
      ← Measure.real_def,cube_event hs ho.measurableSet]
    exact mul_lt_mul_of_pos_left hL hp
  filter_upwards [eventually_lt_of_limsup_lt (h₁.trans_lt h₂)] with m hm
  have hh := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μ (D m).prob) S)).mp hm
  rw [← Measure.real_def,(D m).event ho.measurableSet] at hh
  by_contra! hn
  have hi := setIntegral_mono_on
    (integrableOn_const (C := L) (measure_ne_top_of_subset hs (Q_body _).1.measure_lt_top.ne))
    (D m).law.integrable.integrableOn ho.measurableSet hn
  rw [setIntegral_const,smul_eq_mul] at hi
  exact (not_lt_of_ge hi) hh

lemma lower_seq (h : Regime B ρ D) (hw : Weak D P) {L R : ℝ} (hL : 0 < L)
    (hL' : L < ht n) (hR : 0 ≤ R) (hR' : R < 1) :
    ∀ᶠ m in atTop, ∀ x : V n, (∀ i, |x i| ≤ R) → L ≤ (D m).f x := by
  have hh (σ : Fin n → Bool) := eventually_high h hw (corner_open σ R 1)
    ((corner_sub σ R 1).trans (closed_sub σ hR le_rfl)) (corner_vol σ hR' hR le_rfl)
    hL hL'
  filter_upwards [eventually_all.mpr hh] with m hm
  intro x hx
  apply convex_cover (superlevel (D m).law hL) _ x hx
  intro σ
  obtain ⟨y,hy,hy'⟩ := hm σ
  exact ⟨y,hy',fun i => (hy i).1⟩

lemma upper_seq (h : Regime B ρ D) (hw : Weak D P) {U : ℝ} (hU : ht n < U) :
    ∀ᶠ m in atTop, ∀ x, (D m).f x ≤ U := by
  have hp := ht_pos n
  have hu := hp.trans hU
  have hg : (ht n)^2/U < ht n := by
    rw [div_lt_iff₀ hu,sq]; exact mul_lt_mul_of_pos_left hU hp
  obtain ⟨L,hL,hL'⟩ := exists_between hg
  have h₀ : 0 < L := lt_trans (by positivity) hL
  have h₁ : ht n < Real.sqrt (U*L) := Real.lt_sqrt_of_sq_lt
    ((div_lt_iff₀' hu).mp hL)
  have hh (σ : Fin n → Bool) := eventually_low h hw (corner_closed σ (1/8) (1/4))
    (closed_sub σ (by norm_num) (by norm_num))
    ((corner_vol σ (show (1:ℝ)/8 < 1/4 by norm_num) (by norm_num) (by norm_num)).trans_le
      (measureReal_mono (corner_sub σ _ _)
        (measure_ne_top_of_subset (closed_sub σ (by norm_num) (by norm_num))
          (Q_body _).1.measure_lt_top.ne))) h₁
  filter_upwards [eventually_all.mpr hh,lower_seq h hw h₀ hL'
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)] with m hm ha
  intro x
  by_cases hx : x ∈ Q n
  · let σ := fun i => decide (0 ≤ x i)
    obtain ⟨y,hy,hy'⟩ := hm σ
    let z : V n := fun i => 2 * y i - x i
    have hz : L ≤ (D m).f z := by
      apply ha
      intro i
      have hh := hy i
      have hs := abs_le.mp (hx i)
      unfold z
      by_cases hi : 0 ≤ x i
      · simp [σ,sgn,hi] at hh
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      simp [σ,sgn,hi] at hh
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    by_contra! hn
    have hmid := midpoint (D m).law (hu.trans hn) (h₀.trans_le hz)
    rw [show (1/2:ℝ) • x + (1/2:ℝ) • z = y by
      ext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,z]; ring] at hmid
    have hl := pow_lt_pow_left₀ hy' ((D m).law.nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (mul_pos hu h₀).le] at hl
    exact (not_lt_of_ge ((mul_le_mul hn.le hz h₀.le (hu.trans hn).le).trans hmid)) hl
  rw [(D m).off x hx]
  exact hu.le

end Diagonal.FlatLimit
