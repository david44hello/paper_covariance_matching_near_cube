-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

variable {n : ℕ} {B ρ : ℝ}

lemma upper {n : ℕ} (d : Block (n+1)) (i : Fin (n+1)) (hB : 4 ≤ B) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hz : z B d.f ≤ 1/10^16)
    (hh : 400000000*(z B d.f) ≤ (σ/16)^2) :
    ∀ᵐ t : ℝ, marginal d.f i t ≤ (1+σ)*line t := by
  obtain ⟨_,hs⟩ := marginal_support hB d.law d.off i ((d.small hB i).trans hz)
  obtain ⟨E⟩ := hs.expansion
  filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with t ht ht'
  by_cases hx : |t| ≤ 1
  · have h : |t| < 1 := abs_lt.mpr
      ⟨lt_of_le_of_ne (abs_le.mp hx).1 ht'.symm,lt_of_le_of_ne (abs_le.mp hx).2 ht⟩
    have ha := (abs_le.mp (E.exp_close hσ hσ' (by linarith only [hh,d.small hB i]) h)).2
    rw [line,ite_eq_left hx]
    linarith only [E.formula _ h,ha,hσ,
      mul_nonneg (Real.exp_pos (E.h+E.slope*t)).le (E.bounds _ h).1]
  have hh' := marginal_line d.off i t
  simp [line,hx] at hh' ⊢
  linarith


def Interval (P : LawOn n) (i : Fin n) : Prop :=
  ∀ q : ℝ → ℝ, Continuous q → (∫ x, q (x i) ∂μ P) = ∫ t, q t * line t

lemma unif_bounded {D : ℕ → Block (n+1)} {P : LawOn (n+1)}
    (h : Regime B ρ D) (hw : Weak D P) (i : Fin (n+1)) :
    ∀ q : ℝ → ℝ, Continuous q → ∀ A : ℝ, (∀ t, |q t| ≤ A) →
    (∫ x, q (x i) ∂μ P) = ∫ t, q t * line t := by
  have aux (q : ℝ → ℝ) (hq : Continuous q) (B : ℝ) (hb : ∀ x, |q x| ≤ B) :
      (∫ x, q (x i) ∂μ P) ≤ ∫ t, q t * line t := by
    have hu (σ : ℝ) (hs : 0 < σ) (hs' : σ ≤ 1) :
        (∫ x, q (x i) ∂μ P) + B ≤ (1+σ)*((∫ t, q t * line t) + B) := by
      apply le_of_tendsto ((hw.tests (g := fun x => q (x i)) (hq.comp (continuous_apply i))).add_const B)
      filter_upwards [h.tend.eventually (gt_mem_nhds (show (0:ℝ) < 1/10^16 by norm_num)),
        h.tend.eventually (gt_mem_nhds (show 0 < (σ/16)^2/400000000 by positivity))]
        with n hz ha
      let d := D n
      have hh := upper d i h.large hs hs' (by unfold d; linarith) (by unfold d; linarith)
      have hi := marginal_integrable d.law i
      have h₁ := test_int hq B hb hi
      have h₂ := test_int hq B hb line_integrable
      change (∫ x, q (x i)*d.f x) + B ≤ _
      rw [project_test (box_of_law d.law d.off) i hq B hb]
      have hh' := integral_mono_ae (h₁.add (hi.const_mul B))
        ((h₂.add (line_integrable.const_mul B)).const_mul (1+σ)) (by
          filter_upwards [hh] with t ht'
          simp only [Pi.add_apply]
          linarith only [mul_le_mul_of_nonneg_left ht'
            (show 0 ≤ q t + B by linarith [(abs_le.mp (hb t)).1])])
      simp only [Pi.add_apply] at hh'
      rw [integral_add h₁ (hi.const_mul B),integral_const_mul, marginal_mass d.law,
        integral_const_mul, integral_add h₂ (line_integrable.const_mul B),
        integral_const_mul,line_mass,mul_one] at hh'
      exact hh'
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have he := ge_of_tendsto ((t.const_add 1).mul_const ((∫ t, q t * line t)+B))
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x, q (x i) ∂μ P)+B ≤ (1+r)*((∫ t, q t * line t)+B) by
        filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds zero_lt_one)]
          with r hr hr'; exact hu _ hr hr'.le)
    linarith
  intro q hq B hb
  refine le_antisymm (aux _ hq B hb) ?_
  have hh := aux (fun t => -q t) hq.neg B (by simpa using hb)
  simpa only [neg_mul,integral_neg,neg_le_neg_iff] using hh

variable {D : ℕ → Block n} {P : LawOn n}

lemma interval_limit (h : Regime B ρ D) (hw : Weak D P) (i : Fin n) : Interval P i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro q hq
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq.continuousOn (s := Icc (-1) 1))
    have ht := unif_bounded h hw i (q ∘ trunc) (hq.comp trunc_cont) C
      (fun t => hC _ (abs_le.mp (trunc_mem t)))
    refine Eq.trans ?_ (ht.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hw.supp] with x hx
      simp [trunc_eq (hx i)]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : |t| ≤ 1
    · simp [trunc_eq ht]
    simp [line,ht]

lemma Interval.m1 {i : Fin n} (hi : Interval P i) : (∫ x, x i ∂μ P) = 0 := by
  rw [hi (fun x => x) continuous_id,Direct.line_int,Direct.scalar1,zero_div]
lemma Interval.m2 {i : Fin n} (hi : Interval P i) : (∫ x, x i*x i ∂μ P) = 1/3 := by
  rw [hi (fun x => x*x) (by fun_prop),Direct.line_int,Direct.scalar2]
  norm_num

def moment (P : LawOn n) (i j : Fin n) := ∫ x, x i*x j ∂μ P

lemma cov_limit (h : Regime B ρ D) (hw : Weak D P) (i j : Fin n) :
    Tendsto (fun m => cov (D m).f i j) atTop (𝓝 (moment P i j)) := by
  have hm (i : Fin n) : Tendsto (fun m => mean (D m).f i) atTop (𝓝 0) := by
    rw [← (interval_limit h hw i).m1]
    exact hw.tests (continuous_apply _)
  have hs := (hw.tests (g := fun x => x i*x j) (by fun_prop)).sub ((hm i).mul (hm j))
  simp only [mul_zero,sub_zero] at hs
  exact hs.congr' (.of_forall fun m => (cross_cov (D m).law (D m).off i j).symm)

lemma pair_limit (h : Regime B ρ D) (hw : Weak D P) {i j : Fin n} (hij : i ≠ j) :
    |3 * moment P i j| < 1 := by
  have hl := le_of_tendsto_of_tendsto (cov_limit h hw i j).abs
    (((cov_limit h hw i i).mul (cov_limit h hw j j)).sqrt.const_mul ρ)
    (.of_forall fun m => h.pair m i j hij)
  unfold moment at *
  rw [(interval_limit h hw i).m2,(interval_limit h hw j).m2,
    show (1:ℝ)/3*(1/3)=(1/3)^2 by ring,Real.sqrt_sq (by norm_num)] at hl
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [h.sub]

end Diagonal.FlatLimit
