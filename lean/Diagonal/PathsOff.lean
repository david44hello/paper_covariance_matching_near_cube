-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsMixed
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {U W : ℝ → ℝ}
    {s e C H : ℝ}

theorem continuous_omit (i : Fin (n+1)) : Continuous (fun x : V (n+1) => i.removeNth x) :=
  continuous_pi fun _ => continuous_apply _

/-- Young's inequality on the exceptional conditioning set. -/
theorem bad_cauchy {g : Density n} (hg : IsLaw g) (ho : OnCube g)
    {S : Set (V n)} (hS : MeasurableSet S) (hbad : (∫ x in S, g x) ≤ e^2)
    {u v : Density n} (hu : Continuous u) (hv : Continuous v)
    (hub : ∀ x ∈ Q n, |u x| ≤ H) (hH : 0 ≤ H)
    {a : ℝ} (ha : 0 ≤ a)
    (hv2 : (∫ x, v x^2 * g x) ≤ a^2) (he : 0 ≤ e) :
    |∫ x in S, u x * v x * g x| ≤ H*a*e := by
  let b := ∫ x in S, u x * v x * g x
  let d := H^2*e^2
  have hi := compact_int hg ho (hu.mul hv)
  have hj : Integrable (fun x => v x^2 * g x) := compact_int hg ho (hv.pow 2)
  have ht (c : ℝ) : 2*c*b ≤ c^2*d + a^2 := by
    have hi' := hi.integrableOn (s := S)
    have hj' := hj.integrableOn (s := S)
    have hk := hg.integrable.integrableOn (s := S)
    have h1 : (∫ x in S, 2*c*(u x*v x*g x)) ≤
        ∫ x in S, c^2*H^2*g x + v x^2*g x := by
      apply integral_mono (hi'.const_mul _) ((hk.const_mul _).add hj')
      intro x
      simp only [Pi.add_apply,Pi.mul_apply]
      by_cases hx : x ∈ Q n
      · have hh := pow_le_pow_left₀ (abs_nonneg _) (hub x hx) 2
        rw [sq_abs] at hh
        linarith only [mul_nonneg (hg.nonneg x) (sq_nonneg (c*u x-v x)),
          mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg c) (hg.nonneg x))]
      simp [ho x hx]
    rw [integral_add (hk.const_mul _) hj',integral_const_mul,integral_const_mul] at h1
    have h2 := setIntegral_le_integral (s := S) hj
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hg.nonneg x))
    unfold b d
    linarith only [h1,h2,hv2,mul_le_mul_of_nonneg_left hbad
      (mul_nonneg (sq_nonneg c) (sq_nonneg H))]
  change |b| ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  by_cases hd : d = 0
  · have hb : b = 0 := by
      by_contra hn
      have hl := ht ((a^2+1)/b)
      rw [hd,mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ hn] at hl
      nlinarith
    rw [hb,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hd' : 0 < d := lt_of_le_of_ne (by unfold d; positivity) (Ne.symm hd)
  have hh := ht (b/d)
  field_simp at hh
  unfold d at hh
  linarith only [hh]

namespace Row
variable (D : Row f i s e)

theorem inside_integral (hf : IsLaw f) (ho : OnCube f) {W : Density (n+1)} (hc : Continuous W) :
    (∫ x in {x | x i ∈ D.S.I}, W x*f x) =
      ∫ t in D.S.I, ∫ y, W (i.insertNth t y) * sectionAt f i t y := by
  have hm := D.S.op.measurableSet
  let A := {x : V (n+1) | x i ∈ D.S.I}
  have ha : MeasurableSet A := hm.preimage (measurable_pi_apply i)
  rw [← integral_indicator ha,integrate_split ((compact_int hf ho hc).indicator ha) i,
    ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ D.S.I <;> simp [sectionAt,indicator,A,ht]

include D in
theorem multiplier_eval (hf : IsLaw f) (ho : OnCube f) (hU : Continuous U) :
    Integrable (fun t => diff f U i t * t * marginal f i t) := by
  have hc : Continuous (diff f U i) := hU.sub continuous_const
  let F := fun x : V (n+1) => diff f U i (x i) * x i * f x
  have hi : Integrable F := compact_int hf ho (by fun_prop)
  simpa only [F,sectionAt,marginal,Fin.insertNth_apply_same,integral_const_mul] using
    ((split_integrable_iff F i).mpr hi).integral_prod_left

theorem multiplier_id (hf : IsLaw f) (ho : OnCube f) (hH : BoundedDiff f i id H) :
    |D.multiplier id| ≤ H := by
  have hu : 0 ≤ H := (abs_nonneg _).trans (hH 0 (by norm_num))
  rw [multiplier,← Real.norm_eq_abs]
  have hi := D.multiplier_eval hf ho continuous_id
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hi.integrableOn.norm
    ((marginal_integrable hf i).const_mul H).integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem D.S.op.measurableSet] with t ht
    have hh := D.inside _ ht
    have hm := marginal_nonneg hf i t
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) hh.le).trans (hH _ hh.le)) hm
  refine (setIntegral_le_integral ((marginal_integrable hf i).const_mul H)
    (Eventually.of_forall fun t => mul_nonneg hu (marginal_nonneg hf i t))).trans ?_
  rw [integral_const_mul,marginal_mass hf i,mul_one]

end Row
end Diagonal.Paths
