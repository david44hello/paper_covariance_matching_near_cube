-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeInside
public import Diagonal.EscapePrefix
public import Diagonal.EscapeEntropy
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Assembly of the quantitative bounds. The error threshold applies to all
dimensions at once. In particular the same threshold can be used on the
leading marginals in the proof of `remove_op`. -/

/-- Only the TV half of Theorem 1.4 is needed. -/
def LinearAt (ρ C : ℝ) : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {g : Density n}, IsLaw g → OnCube g → Pair g ρ →
    tv g (cube n) ≤ C * (Z g + meanNorm g)

def LinearInput : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ, 0 < C ∧ LinearAt ρ C


def ScalarInput : Prop := ∀ {m : ℕ} {g : Density m}, IsLaw g → IntervalScalar g

def QuadraticInput : Prop := ∃ P : ℝ, 0 < P ∧
  ∀ {m : ℕ} {g : Density m}, IsLaw g → Centered g → UnitVar g → Op g 1 → Quadratic g P

def TailsAt (ρ τ L : ℝ) : Prop :=
  ∀ {m : ℕ} {g : Density m}, IsLaw g → Centered g → UnitVar g → Pair g ρ →
    escape g ≤ τ → Joint g L ∧ Overshoot g L ∧ (Op g 1 → Directional g L)

def TailInput : Prop := ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ τ L : ℝ, 0 < τ ∧ 1 ≤ L ∧ TailsAt ρ τ L

theorem small_tv (hn : 1 ≤ n) (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {ρ C L : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : Pair f ρ)
    (hC : 0 < C) (hl : LinearAt ((1 + ρ) / 2) C) (hi : IntervalScalar f)
    (hL : 1 ≤ L) (hd : Directional f L) (hs : total f ≤ 2 * escape f)
    (he : L * escape f ≤ (1 - ρ) / 120) :
    tv f (cube n) ≤ (1 + C * (148 * L)) * escape f := by
  have hsmall : escape f ≤ 1 / 2 := by
    linarith only [he, hr, mul_le_mul_of_nonneg_right hL (escape_nn hf)]
  have hpair := keep_pair hf hc hv hr hr' hp hsmall hL hd hs (by linarith)
  have hpos : 0 < mass f (Q n) := lt_of_lt_of_le (by norm_num) (half_mass hf hsmall)
  have hg := keep_law hf hpos
  have h1 := tv_triangle hf hg (cube_isLaw n)
  rw [keep_tv hf hpos] at h1
  have h2 := hl hn hg (keep_cube _) hpair
  have h3 := keep_m_Z hf hc hv hsmall hL hd hs hi
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hC.le]

theorem positive_cutoff {τ ρ L T B r : ℝ} (hτ : 0 < τ) (hρ : ρ < 1) (hL : 0 < L)
    (hT : 0 < T) (hB : 0 < B) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, e ≤ δ →
      e ≤ τ ∧ L * e ≤ (1 - ρ) / 120 ∧ T * e ≤ 1 / 4 ∧ B * e ≤ 1 / 4 ∧ T * e ≤ r := by
  have hu : 0 < 1 - ρ := sub_pos.mpr hρ
  refine ⟨min τ (min (((1-ρ)/120)/L) (min ((1/4)/T) (min ((1/4)/B) (r/T)))), by positivity, ?_⟩
  intro e he
  simp only [le_min_iff, le_div_iff₀ hL, le_div_iff₀ hT, le_div_iff₀ hB] at he
  simpa only [mul_comm e] using he


theorem assemble (hl : LinearInput) (hi : ScalarInput) (hq : QuadraticInput)
    (hpr : Prekopa) (ht : TailInput) (hlower : LocalTV) : Conclusion := by
  obtain ⟨c, r, hc0, hr0, lower⟩ := hlower
  obtain ⟨P, hP, quad⟩ := hq
  refine ⟨c, hc0, ?_⟩
  intro ρ hr hr'
  obtain ⟨C, hC, lin⟩ := hl ((1+ρ)/2) (by linarith) (by linarith)
  obtain ⟨τ, L, hτ, hL, tails⟩ := ht ρ hr hr'
  have hL0 : 0 < L := by linarith
  let T := 1 + C * (148 * L)
  let B := 8 * P * T
  have hT : 0 < T := by unfold T; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨δ, hδ, cutoff⟩ := positive_cutoff hτ hr' hL0 hT hB hr0
  have local_bounds {m : ℕ} {g : Density m} (hm : 1 ≤ m) (hg : IsLaw g)
      (hc : Centered g) (hv : UnitVar g) (hp : Pair g ρ) (he : escape g ≤ δ) (hop : Op g 1) :
      total g ≤ 2 * escape g ∧ tv g (cube m) ≤ T * escape g ∧
      covError g ^ 2 ≤ B * escape g ∧ G g ≤ (4 * (1 + L) + 2 * B) * escape g := by
    obtain ⟨het, hes, hetv, heb, _⟩ := cutoff _ he
    obtain ⟨hj, hos, hd⟩ := tails hg hc hv hp het
    have hs := sum_bound hg hL0.le hj (by linarith)
    have htv : tv g (cube m) ≤ T * escape g :=
      small_tv hm hg hc hv hr hr' hp hC lin (hi hg) hL (hd hop) hs hes
    have hcov : covError g ^ 2 ≤ B * escape g := by
      have h := cov_bound hg hc hv hP (quad hg hc hv hop)
        (quad (cube_isLaw m) (cube_centered m) (cube_var m) (cube_op m)) (htv.trans hetv)
      exact h.trans ((mul_le_mul_of_nonneg_left htv (by positivity : (0:ℝ) ≤ 8 * P)).trans_eq
        (by unfold B; ring))
    have hg' := gap_upper hg hv (hcov.trans heb) (entropy_est hg hc hv hL0.le hos)
    refine ⟨hs, htv, hcov, ?_⟩
    linarith only [hg', hcov, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 + L)]
  have under_op {m : ℕ} {g : Density m} (hg : IsLaw g)
      (hc : Centered g) (hv : UnitVar g) (hp : Pair g ρ) (he : escape g ≤ δ) (hop : Op g 1) :
      covError g ^ 2 ≤ 1 / 4 := by
    by_cases hm : 1 ≤ m
    · exact (local_bounds hm hg hc hv hp he hop).2.2.1.trans (cutoff _ he).2.2.2.1
    have : m = 0 := by omega
    subst m
    simp [covError]
  let D := max (1 / δ) (max T (max (2 + B) (4 * (1 + L) + 2 * B)))
  have hD : 1 / δ ≤ D := le_max_left _ _
  have hD' : max T (max (2 + B) (4 * (1 + L) + 2 * B)) ≤ D := le_max_right _ _
  simp only [max_le_iff] at hD'
  refine ⟨D, δ, lt_of_lt_of_le (by positivity) hD, hδ, ?_⟩
  intro n hn f hf hc hv hp
  refine ⟨escape_le_tv hf, ?_⟩
  have he0 := escape_nn hf
  by_cases he : escape f ≤ δ
  · have hop := remove_op hpr under_op hf hc hv hp he
    obtain ⟨hs, htv, hcov, hg⟩ := local_bounds hn hf hc hv hp he hop
    refine ⟨htv.trans (mul_le_mul_of_nonneg_right hD'.1 he0), fun _ => ⟨hs, ?_,
      hg.trans (mul_le_mul_of_nonneg_right hD'.2.2 he0), ?_⟩⟩
    · change total f + covError f ^ 2 ≤ _
      linarith only [hs, hcov, mul_le_mul_of_nonneg_right hD'.2.1 he0]
    · intro hev
      exact lower hn hf hc hev ((d_le_tv f).trans (htv.trans (cutoff _ he).2.2.2.2))
  refine ⟨(tv_le_one hf (cube_isLaw n)).trans ?_, fun h => (he h).elim⟩
  have h1 := (div_le_iff₀ hδ).mp hD
  exact h1.trans (mul_le_mul_of_nonneg_left (not_le.mp he).le
    ((by positivity : (0:ℝ) ≤ 1 / δ).trans hD))

end Escape
end Diagonal
