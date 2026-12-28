-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsOff
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {U W : ℝ → ℝ}
    {s e C H : ℝ}
namespace Row
variable (D : Row f i s e)

theorem mix_core (hf : IsLaw f) (ho : OnCube f) (hU : Continuous U)
    (hH : BoundedDiff f i U H) (hH0 : 1 ≤ H) {F : Density n} (hc : Continuous F)
    {b k θ : ℝ} (hk : 0 ≤ k) (hθ : 0 ≤ θ)
    (hlin : ∀ t ∈ D.S.I, |D.value t F - D.value 0 F - b*t| ≤ k*(D.r t+e)+θ) :
    |(∫ x in {x | x i ∈ D.S.I},
        diff f U i (x i) * (F (i.removeNth x) - D.value 0 F) * f x) -
        b*D.multiplier U| ≤ 4*H*k*e + H*θ := by
  let G := fun x : V (n+1) => diff f U i (x i) * (F (i.removeNth x) - D.value 0 F)
  have ha : Continuous (diff f U i) := hU.sub continuous_const
  have hg : Continuous G := (ha.comp (continuous_apply i)).mul
    ((hc.comp (continuous_omit i)).sub continuous_const)
  let B := fun t => ∫ y, G (i.insertNth t y) * sectionAt f i t y
  have hi : Integrable B :=
    ((split_integrable_iff _ i).mpr (compact_int hf ho hg)).integral_prod_left
  have hj := D.multiplier_eval hf ho hU
  have h0 : 0 ≤ H := by linarith
  have he := D.e_nn
  have hi' := hi.integrableOn (s := D.S.I)
  have hj' := hj.integrableOn (s := D.S.I)
  let J := fun t => 2*H*k * (line t*D.r t) + (H*k*e+H*θ)*marginal f i t
  have hJ : Integrable J :=
    (D.integrable.const_mul _).add ((marginal_integrable hf i).const_mul _)
  have hnn (t : ℝ) : 0 ≤ J t := by
    have hl : 0 ≤ line t := by unfold line; split <;> norm_num
    have := D.nn t
    have := marginal_nonneg hf i t
    unfold J
    positivity
  rw [D.inside_integral hf ho hg,multiplier,← integral_const_mul b]
  erw [← integral_sub hi' (hj'.const_mul b),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi'.sub (hj'.const_mul b)).norm hJ.integrableOn ?_).trans
      ((setIntegral_le_integral hJ (Eventually.of_forall hnn)).trans ?_))
  · filter_upwards [ae_restrict_mem D.S.op.measurableSet] with t ht
    have hp := (D.S.laws t ht).1
    have hm := D.upper t (D.inside _ ht)
    have ht' := (D.inside _ ht).le
    have hw : B t = diff f U i t * (D.value t F - D.value 0 F) * marginal f i t := by
      have hx : ∀ y, G (i.insertNth t y) * sectionAt f i t y =
          diff f U i t * (F y * sectionAt f i t y - D.value 0 F * sectionAt f i t y) := by
        intro y
        simp only [G,Fin.removeNth_insertNth,Fin.insertNth_apply_same]
        ring
      unfold B
      simp only [hx]
      rw [integral_const_mul,integral_sub (section_int hf ho i t hc)
        (section_int hf ho i t continuous_const),integral_const_mul,D.value_eq ht hc]
      unfold marginal
      ring
    have hq := mul_le_mul_of_nonneg_right
      (mul_le_mul (hH t ht') (hlin t ht) (abs_nonneg _) h0) hp.le
    have heq : B t - b*(diff f U i t*t*marginal f i t) =
        diff f U i t * (D.value t F - D.value 0 F - b*t) * marginal f i t := by rw [hw]; ring
    change ‖B t - b*(diff f U i t*t*marginal f i t)‖ ≤ J t
    rw [heq, Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp]
    unfold J
    rw [line,if_pos ht']
    linarith only [hq,mul_le_mul_of_nonneg_left hm
      (mul_nonneg (mul_nonneg h0 hk) (D.nn t))]
  unfold J
  rw [integral_add (D.integrable.const_mul _) ((marginal_integrable hf i).const_mul _),
    integral_const_mul,integral_const_mul,marginal_mass hf i]
  linarith only [mul_le_mul_of_nonneg_left D.size (show 0 ≤ H*k by positivity),
    mul_nonneg (mul_nonneg h0 hk) he]


theorem mix_bound (hs : 1 ≤ s) (hC : 1 ≤ C) (hf : IsLaw f) (ho : OnCube f)
    (hU : Continuous U) (hW : Continuous W) (hH : BoundedDiff f i U H) (hH0 : 1 ≤ H)
    (hb : D.BadMass) (hv : D.Second W H) {u : V n} (hu : N u ≤ 1)
    {b θ : ℝ} (hθ : 0 ≤ θ)
    (hlin : ∀ t ∈ D.S.I, |D.value t (project W u) - D.value 0 (project W u) - b*t| ≤
        H*((C+21)*s)*(D.r t+e)+θ) :
    |L u (row (mixed f U W) i) - b*D.multiplier U| ≤
      (5*H^2*(C+21))*s*e + H*θ := by
  let F := project W u
  let A := {x : V (n+1) | x i ∈ D.S.I}
  let V' := fun x : V (n+1) => F (i.removeNth x) - D.value 0 F
  have hc := project_cont hW u
  have hw : Continuous V' := (hc.comp (continuous_omit i)).sub continuous_const
  have ha : Continuous (fun x : V (n+1) => diff f U i (x i)) :=
    (hU.comp (continuous_apply _)).sub continuous_const
  have hm : MeasurableSet A := D.S.op.measurableSet.preimage (measurable_pi_apply i)
  have h0 : 0 ≤ H := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hC0 : 0 ≤ C := by linarith
  have h1 := bad_cauchy hf ho hm.compl hb ha hw (fun x hx => hH _ (hx i)) h0
    (mul_nonneg h0 hs0) (hv u hu) D.e_nn
  have h2 := D.mix_core hf ho hU hH hH0 hc (by positivity : 0 ≤ H*((C+21)*s)) hθ hlin
  have hi : Integrable (fun x => diff f U i (x i) * V' x * f x) :=
    compact_int hf ho (ha.mul hw)
  rw [mixed_row hf ho hU hW i u (D.value 0 F)]
  change |(∫ x, diff f U i (x i) * V' x * f x) - _| ≤ _
  rw [← integral_add_compl hm hi,add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans ?_)
  have he := D.e_nn
  linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ C+21 by linarith)
    (show 0 ≤ H^2*s*e by positivity)]

end Row
end Diagonal.Paths
