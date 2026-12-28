-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsInterval
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {s e H : ℝ} {h : ℝ → ℝ}

structure CompactTest (h : ℝ → ℝ) (H : ℝ) : Prop where
  large : 2 ≤ H
  cont : Continuous h
  lip : ∀ x y, |h x - h y| ≤ H*|x-y|
  bound : ∀ x, |h x| ≤ H/2
  supp : ∀ x, 1/2 ≤ |x| → h x = 0
  zero : Eval (fun t => h t * line t) 0
  norm : Eval (fun t => h t * t * line t) (1/3)

theorem CompactTest.translate (ht : CompactTest h H) {a : ℝ} (ha : |a| ≤ 1/2) :
    (∫ t, (h (t+a)-h t)*line t) = 0 := by
  have he (b : ℝ) (hb : |b| ≤ 1/2) (t : ℝ) : h (t+b)*line t = h (t+b)*(1/2) := by
    by_cases hu : |t| ≤ 1
    · simp [line,hu]
    have hv := abs_sub (t+b) b
    rw [add_sub_cancel_right] at hv
    rw [ht.supp _ (by linarith),zero_mul,zero_mul]
  have hi : Integrable h := by
    have he' : (fun t => 2*(h t * line t)) = h := by
      ext t
      have := he 0 (by norm_num) t
      rw [add_zero] at this
      rw [this]
      ring
    rw [← he']
    exact ht.zero.1.const_mul _
  have hb : Integrable (fun t => h (t+a)) := hi.comp_add_right a
  simp only [sub_mul,he a ha]
  rw [integral_sub (hb.mul_const _) ht.zero.1,integral_mul_const,integral_add_right_eq_self,ht.zero.2]
  have hz := ht.zero.2
  have he' (t : ℝ) : h t * line t = h t * (1/2) := by simpa using he 0 (by norm_num) t
  simp only [he',integral_mul_const] at hz
  linarith

namespace Row
variable (D : Row f i s e)

/-- The fixed-dimensional flatness information used for translations.
Only one transverse coordinate at a time is tested. -/
def Close (H : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1/2 → ∀ j : Fin n, ∀ W : ℝ → ℝ, Continuous W →
    ∀ K : ℝ, 0 ≤ K → (∀ x, |x| ≤ 1 → |W x| ≤ K) →
      |D.value t (fun y => W (y j)) - ∫ x, W x * line x| ≤ K/(64*H^2)

theorem close_shift (hc : D.Close H) (ht : CompactTest h H) : D.Shift h H := by
  intro j t h1
  have hH : 0 < H := by linarith [ht.large]
  have h2 (x : ℝ) (hx : |x| ≤ 1/2) : |D.M x j| ≤ 1/(64*H^2) := by
    have hu := hc x hx j id continuous_id 1 zero_le_one (fun _ h => h)
    rw [show (∫ t, id t * line t) = 0 from line_x.1.2,sub_zero] at hu
    exact hu
  have h3 : |D.slope j| ≤ 1/2 := by
    refine (abs_sub _ _).trans ?_
    have hh : 1/(64*H^2) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [ht.large])
    linarith [h2 (1/2) (by norm_num),h2 (-1/2) (by norm_num)]
  let a := t*D.slope j
  have ha : |a| ≤ |D.slope j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hw := ht.cont
  have he := hc 0 (by norm_num) j (fun x => h (x+a)-h x) (by fun_prop)
    (H*|D.slope j|) (by positivity) (fun x _ => (ht.lip _ _).trans
      (mul_le_mul_of_nonneg_left (by simpa using ha) hH.le))
  rw [ht.translate (ha.trans h3),sub_zero] at he
  have hu : Continuous (fun x : Points n => h (coords x j+a)) :=
    hw.comp ((continuous_coordinate j).add continuous_const)
  have hv : Continuous (fun x : Points n => h (coords x j)) :=
    hw.comp (continuous_coordinate j)
  unfold value expect at *
  erw [integral_sub (test_integrable _ hu) (test_integrable _ hv)] at he
  refine he.trans (le_of_eq ?_)
  field_simp

theorem multiplier_lower (hf : IsLaw f) (ho : OnCube f) (ht : CompactTest h H)
    (he : H*e ≤ 1/8) : 1/8 ≤ D.multiplier h := by
  have hH : 0 < H/2 := by linarith [ht.large]
  have h1 := D.tv_marginal hf ho ht.cont hH.le (fun x _ => ht.bound x) ht.zero
  rw [sub_zero] at h1
  let g := fun t => h t*t
  have hg : Continuous g := ht.cont.mul continuous_id
  have hb (x : ℝ) (hx : |x| ≤ 1) : |g x| ≤ H/2 := by
    rw [show g x = h x*x by rfl, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (ht.bound x)
  have h2 := D.tv_marginal hf ho hg hH.le hb ht.norm
  have hx := eval_coordinate hf ho (show BoundedTest g (H/2) from ⟨hg,hH,hb⟩) i
  have hi := (eval_coordinate hf ho id_test i).1
  have hm : |∫ t in D.S.I, t * marginal f i t| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.integrableOn.norm
      (marginal_integrable hf i).integrableOn ?_).trans
      ((setIntegral_le_integral (marginal_integrable hf i)
        (Eventually.of_forall (marginal_nonneg hf i))).trans (marginal_mass hf i).le))
    filter_upwards [ae_restrict_mem D.S.op.measurableSet] with t ht'
    change ‖t*marginal f i t‖ ≤ marginal f i t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (marginal_nonneg hf i t)]
    exact mul_le_of_le_one_left (marginal_nonneg hf _ _) (D.inside _ ht').le
  have heq : (∫ t in D.S.I, g t*marginal f i t) = Affinity.average f g i := by
    rw [← integral_indicator D.S.op.measurableSet,← hx.2]
    apply integral_congr_ae
    filter_upwards with t
    by_cases hh : t ∈ D.S.I
    · rw [indicator_of_mem hh]
    have hu : 1/2 ≤ |t| := le_of_not_ge (fun h => hh (D.center _ h))
    simp [hh,g,ht.supp t hu]
  have hle := (abs_mul (Affinity.average f h i) (∫ t in D.S.I, t*marginal f i t)).le.trans
    ((mul_le_of_le_one_right (abs_nonneg _) hm).trans h1)
  unfold multiplier diff
  simp only [sub_mul,mul_assoc (Affinity.average f h i)]
  erw [integral_sub hx.1.integrableOn (hi.integrableOn.const_mul _),
    integral_const_mul]
  change _ ≤ (∫ t in D.S.I, g t * marginal f i t) -
    Affinity.average f h i * (∫ t in D.S.I, t*marginal f i t)
  rw [heq]
  linarith only [(abs_le.mp h2).1,(le_abs_self _).trans hle,he]

end Row
end Diagonal.Paths
