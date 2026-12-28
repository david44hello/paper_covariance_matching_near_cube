-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripLaw
public import Diagonal.StripMass
public import Diagonal.StripReduction
public import Diagonal.StripSharp
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal


namespace StripProof

theorem sharpness : StripSharpness := by
  intro α p₀ c hα hp₀ hc
  obtain ⟨p, hp, hp', hsmall, K, hK, hq, hv, hd, hz⟩ := sharp_volume hα hp₀ hc
  obtain ⟨L, hL, hq', hv', hd', _, hz'⟩ :=
    sharp_tv hα hp hsmall hc (show (0 : ℝ) < 1 by norm_num)
  exact ⟨⟨p, K, hp, by linarith, hp'.le, hK, hq, (div_eq_iff (by norm_num)).mpr hv,
            lt_of_lt_of_le (by norm_num) hd, hz⟩,
         ⟨p, L, hp, by linarith, hp'.le, hL, hq', (div_eq_iff (by norm_num)).mpr hv', hd', hz'⟩⟩

theorem small_volume {p₀ c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (peak : StripPeakBranch p₀ c C) : SmallVolumeStrips (cutoff p₀ C) c := by
  intro n hn K p hK hq hv hp hp'
  have hp1 : p < 1 :=
    lt_of_le_of_lt (hp'.trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
  obtain ⟨hz,hstrip⟩ := small hC hc peak hn hK hK.isLaw hq hp hp'
    ((div_eq_iff (by positivity)).mp hv)
  have heq : Z (uniform K) = modelZ p ↔ IsStrip K p := by
    refine ⟨hstrip, ?_⟩
    rintro ⟨i,j,s,hij,rfl⟩
    exact (model hp hp1 hij s).2
  refine ⟨hz, heq, ?_⟩
  intro i j hij s
  obtain ⟨hvol,hmodel⟩ := model hp hp1 hij s
  refine ⟨(div_eq_iff (by positivity)).mpr hvol,hmodel,?_⟩
  rw [← heq, ← hmodel, Z, Z]
  constructor <;> intro h <;> linarith

end StripProof

/-- Theorem 1.1, conditional only on the uncentered separated branch of
Theorem 1.2. The coefficient c is unchanged when the threshold is reduced.
The sharpness statement is independent of the density theorem. -/
theorem theorem_1_1 {p₀ c C : ℝ} (hp₀ : 0 < p₀) (hc : 0 < c) (hC : 0 < C)
    (peak : StripPeakBranch p₀ c C) :
    (∃ p₁ c₁ : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c₁ ∧ SmallVolumeStrips p₁ c₁) ∧
    StripSharpness := by
  refine ⟨⟨StripProof.cutoff p₀ C, c, ?_, ?_, hc, StripProof.small_volume hc hC peak⟩,
    StripProof.sharpness⟩
  · unfold StripProof.cutoff
    positivity
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)

end Diagonal
