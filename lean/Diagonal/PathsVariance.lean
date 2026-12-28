-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsCompact
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {s e H C : ℝ} {W : ℝ → ℝ}

def Concentration (f : Density (n+1)) (i : Fin (n+1)) (s H : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ u : V n, N u ≤ 1 → ∃ b : ℝ,
    (∫ x, (project W u (i.removeNth x) - b)^2 * f x) ≤ (H*s/16)^2

namespace Row
variable (D : Row f i s e)

/-- A good central section for a scalar observable of small global
second moment, selected separately for every observable. -/
theorem pick (hf : IsLaw f) (ho : OnCube f) (he : e ≤ 1/2)
    {F : Density n} (hc : Continuous F) {b d : ℝ} (hd : 0 < d)
    (hv : (∫ x, (F (i.removeNth x)-b)^2 * f x) ≤ (d/16)^2) :
    ∃ t : ℝ, |t| ≤ 1/2 ∧ |D.value t F - b| ≤ d/4 := by
  by_contra! hn
  let A := Icc (-(1/2):ℝ) (1/2)
  let G := fun x : V (n+1) => (F (i.removeNth x)-b)^2 * f x
  have hi : Integrable G :=
    compact_int hf ho (((hc.comp (continuous_omit i)).sub continuous_const).pow 2)
  have hh : (∫ t in A, d^2/64) ≤ ∫ x, G x := by
    rw [integrate_split hi i]
    have hg := ((split_integrable_iff _ i).mpr hi).integral_prod_left
    refine le_trans ?_ (setIntegral_le_integral hg (s := A) (Eventually.of_forall
      fun t => integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hf.nonneg _)))
    apply integral_mono_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne) hg.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with t ht
    have ht' : |t| ≤ 1/2 := abs_le.mpr ht
    have hm : 1/4 ≤ marginal f i t := by
      linarith only [(abs_le.mp (D.shift t (by linarith))).1, D.inner t ht',he]
    have hw : (D.value t F - b)^2 ≤ D.value t (fun y => (F y-b)^2) := by
      have h1 : Continuous (fun x : Points n => F (coords x)) := hc.comp coords_cont
      have h2 := square_expect (D.S.A t) (h1.sub (continuous_const (y := b)))
      have heq : expect (D.S.A t) (fun x => F (coords x)-b) = D.value t F - b := by
        unfold expect value
        rw [integral_sub (test_integrable _ h1) (integrable_const _)]
        simp [expect]
      change expect _ (fun x => F (coords x) - b) ^ 2 ≤ _ at h2
      rw [heq] at h2
      exact h2
    have hh' := pow_le_pow_left₀ (by positivity) (hn t ht').le 2
    rw [sq_abs] at hh'
    have h3 : (∫ y, sectionAt G i t y) = marginal f i t * D.value t (fun y => (F y-b)^2) := by
      simp only [G,sectionAt,Fin.removeNth_insertNth]
      exact D.value_eq (D.center _ ht') ((hc.sub continuous_const).pow 2)
    rw [h3]
    linarith only [mul_le_mul hm (hh'.trans hw) (sq_nonneg _) (marginal_nonneg hf i t)]
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul] at hh
  unfold G at hh
  nlinarith

theorem second_bound (hf : IsLaw f) (ho : OnCube f) (hs : 1 ≤ s) (hH : 128 ≤ H)
    (hC : 1 ≤ C) (hc : Chords D C) (he : C*e ≤ 1/2)
    (hm : ∀ t : ℝ, |t| ≤ 1/2 → N (D.M t-D.M 0) ≤ 2*s)
    (hW : Continuous W) (hL : ∀ x y, |W x-W y| ≤ H/128*|x-y|)
    (h : Concentration f i s H W) : D.Second W H := by
  intro u hu
  have h0 : 0 < H := by linarith
  have hs0 : 0 < s := by linarith
  have hC0 : 0 ≤ C := by linarith
  have he' : e ≤ 1/2 := by linarith only [he,mul_le_mul_of_nonneg_right hC D.e_nn]
  obtain ⟨b,hb⟩ := h _ hu
  let F := project W u
  have hf' := project_cont hW u
  obtain ⟨t,ht,ht'⟩ := D.pick hf ho he' hf' (show 0 < H*s by positivity) hb
  have h1 := D.compare hs hC hc (project_lip hW (by positivity) hL hu) (D.center t ht) 0
  simp only [sub_zero,add_zero] at h1
  have hw : C*s*D.r t + N (D.M t-D.M 0) ≤ 3*s := by
    linarith only [hm _ ht,mul_le_mul_of_nonneg_left (D.inner _ ht) (mul_nonneg hC0 hs0.le),
      mul_le_mul_of_nonneg_right he hs0.le,hs0]
  have h2 : |b-D.value 0 F| ≤ H*s/2 := by
    rw [abs_sub_comm]
    refine (abs_sub_le _ (D.value t F) _).trans ?_
    rw [abs_sub_comm]
    unfold F
    linarith only [h1,ht',mul_le_mul_of_nonneg_left hw h0.le,mul_pos h0 hs0]
  let G := fun x : V (n+1) => F (i.removeNth x)
  have hg : Continuous G := hf'.comp (continuous_omit i)
  have hi (a : ℝ) : Integrable (fun x => (G x-a)^2 * f x) :=
    compact_int hf ho (by fun_prop)
  have h3 : (∫ x, (G x-D.value 0 F)^2*f x) ≤
      ∫ x, 2*((G x-b)^2*f x) + 2*(b-D.value 0 F)^2*f x := by
    apply integral_mono (hi _) (((hi b).const_mul _).add (hf.integrable.const_mul _))
    intro x
    simp only [Pi.add_apply]
    linarith only [mul_nonneg (hf.nonneg x) (sq_nonneg (G x-2*b+D.value 0 F))]
  rw [integral_add ((hi b).const_mul _) (hf.integrable.const_mul _),integral_const_mul,
    integral_const_mul,hf.mass] at h3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h4
  change (∫ x, (G x-b)^2*f x) ≤ _ at hb
  change (∫ x, (G x-D.value 0 F)^2*f x) ≤ _
  linarith only [h3,hb,h4,sq_nonneg (H*s)]

end Row
end Diagonal.Paths
