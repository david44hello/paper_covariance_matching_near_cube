-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsExpand
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {s d e H : ℝ} {h : ℝ → ℝ}

namespace Row
variable (D : Row f i s e)

theorem good_mass (hf : IsLaw f) (ho : OnCube f) (hI : D.S.I = core d)
    (hd : 0 ≤ d) (he : e = 32*Real.sqrt d) : D.BadMass := by
  let w := 64*d
  have hw : 0 ≤ w := by unfold w; positivity
  have hm := D.S.op.measurableSet
  have hA : MeasurableSet {x : V (n+1) | x i ∉ D.S.I} :=
    hm.compl.preimage (measurable_pi_apply i)
  let G := {x : V (n+1) | x i ∉ D.S.I}.indicator f
  have hg : Integrable G := hf.integrable.indicator hA
  unfold BadMass
  rw [← integral_indicator hA,integrate_split hg i]
  let A := Icc (-1 : ℝ) (-1+w)
  let B := Icc (1-w) (1:ℝ)
  let F := fun _ : ℝ => (1:ℝ)
  have ha : Integrable (A.indicator F) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hb : Integrable (B.indicator F) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  refine (integral_mono_ae ((split_integrable_iff G i).mpr hg).integral_prod_left (ha.add hb)
    ?_).trans ?_
  · filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with t h1 h2
    have hn : 0 ≤ (A.indicator F + B.indicator F) t :=
      add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases ht : |t| ≤ 1
    · have ht' := abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp ht).1 h2.symm,
        lt_of_le_of_ne (abs_le.mp ht).2 h1⟩
      by_cases hi : t ∈ D.S.I
      · simpa [G,sectionAt,indicator,hi] using hn
      have ha' : t ∈ A ∨ t ∈ B := by
        rw [hI] at hi
        change ¬|t| < 1-w at hi
        rw [abs_lt] at hi ht'
        simp only [A,B,mem_Icc]
        grind
      have hh : 1 ≤ (A.indicator F+B.indicator F) t := by
        simp only [Pi.add_apply,indicator,F]
        split_ifs <;> norm_num <;> tauto
      have hz : (∫ y, sectionAt G i t y) = marginal f i t := by
        simp [G,marginal,sectionAt,hi]
      exact hz.le.trans ((D.upper _ ht').trans hh)
    have hz : ∀ y, f (i.insertNth t y) = 0 :=
      fun _ => ho _ (fun hx => ht (by simpa using hx i))
    simpa [G,sectionAt,indicator,hz] using hn
  simp only [Pi.add_apply]
  rw [integral_add ha hb,integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc]
  unfold F
  rw [setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,smul_eq_mul,he,mul_pow,Real.sq_sqrt hd]
  unfold w
  linarith

include D in
theorem tv_marginal (hf : IsLaw f) (ho : OnCube f) {g : ℝ → ℝ}
    (hg : Continuous g) (hH : 0 ≤ H) (hb : ∀ t, |t| ≤ 1 → |g t| ≤ H)
    {w : ℝ} (h0 : Eval (fun t => g t*line t) w) :
    |Affinity.average f g i - w| ≤ H * e := by
  have hw := eval_coordinate hf ho (show BoundedTest g (H+1) from
    ⟨hg,by linarith,fun t ht => (hb t ht).trans (by linarith)⟩) i
  have he := eval_minus hw h0
  rw [← he.2,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae he.1.norm
    (D.integrable.const_mul H) ?_).trans ?_)
  · filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with t h1 h2
    by_cases ht : |t| ≤ 1
    · have ht' := abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp ht).1 h2.symm,
        lt_of_le_of_ne (abs_le.mp ht).2 h1⟩
      simp only [Real.norm_eq_abs,line,ite_eq_left ht,← mul_sub,abs_mul]
      refine mul_le_mul (hb t ht) ?_ (abs_nonneg _) hH
      have := D.shift _ ht'
      rw [abs_le] at this ⊢
      constructor <;> linarith
    have hm := marginal_line ho i t
    simp [line,ht] at hm
    simp [line,ht,← hm]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left D.size hH

end Row
end Diagonal.Paths
