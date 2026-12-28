-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsCorner
public import Diagonal.CompactTestsBump
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {F : ℝ → ℝ → ℝ} {a b c d H : ℝ} {h : ℝ → ℝ}

theorem exp_lip {u v : ℝ} (hu : u ≤ 2) :
    Real.exp u - Real.exp v ≤ Real.exp 2 * |u-v| := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
  rw [← Real.exp_add, add_sub_cancel] at he
  have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (abs_nonneg (u-v))
  linarith only [he,hm,mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (Real.exp_pos u).le]

def density (F : ℝ → ℝ → ℝ) (x y : ℝ) := Real.exp (-F x y) / 4

theorem density_joint (p : Patch F) : Joint (density F) :=
  (Real.continuous_exp.comp p.cont.neg).div_const _

theorem mid_outer {a : ℝ} (ha : a ∈ middle) : a ∈ outer :=
  ⟨by linarith [ha.1],by linarith [ha.2]⟩

theorem density_det (p : Patch F) (ha : a ∈ middle) (hb : b ∈ middle)
    (hc : c ∈ middle) (hd : d ∈ middle) :
    |density F a c * density F b d - density F b c * density F a d| ≤
      (8 * Real.exp 2) * Real.sqrt (energy F * energy (fun x y => F y x)) := by
  let u := -F a c + -F b d
  let v := -F b c + -F a d
  have hu : u ≤ 2 := by
    unfold u
    linarith [(abs_le.mp (p.bdd _ (mid_outer ha) _ (mid_outer hc))).1,
      (abs_le.mp (p.bdd _ (mid_outer hb) _ (mid_outer hd))).1]
  have hv : v ≤ 2 := by
    unfold v
    linarith [(abs_le.mp (p.bdd _ (mid_outer hb) _ (mid_outer hc))).1,
      (abs_le.mp (p.bdd _ (mid_outer ha) _ (mid_outer hd))).1]
  have h1 := exp_lip (v := v) hu
  have h2 := exp_lip (v := u) hv
  rw [abs_sub_comm v u] at h2
  have he : |u-v| = |cross F a b c d| := by
    rw [show u-v = -cross F a b c d by unfold u v cross; ring,abs_neg]
  rw [he] at h1 h2
  have hh := mul_le_mul_of_nonneg_left (cross_bound p ha hb hc hd) (Real.exp_pos 2).le
  unfold u v at h1 h2
  unfold density
  rw [abs_le]
  rw [Real.exp_add,Real.exp_add] at h1 h2
  constructor <;> linarith only [hh,h1,h2]

theorem int_mid {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g middle :=
  hg.continuousOn.integrableOn_Icc

theorem abs_mid {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ}
    (hh : ∀ x ∈ middle, |g x| ≤ r) : |∫ x in middle, g x| ≤ r := by
  have he := setIntegral_mono_on (int_mid hg.abs) (int_mid continuous_const)
    measurableSet_Icc hh
  refine abs_integral_le_integral_abs.trans (he.trans_eq ?_)
  rw [setIntegral_const,smul_eq_mul]
  norm_num [middle,lineBox,Real.volume_real_Icc]

theorem det_integral {A B C D : ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (hd : Continuous D)
    {r : ℝ} (h : ∀ x ∈ middle, ∀ y ∈ middle, |A x * B y - C x * D y| ≤ r) :
    |(∫ x in middle, A x) * (∫ y in middle, B y) -
      (∫ x in middle, C x) * (∫ y in middle, D y)| ≤ r := by
  rw [← integral_mul_const,← integral_mul_const (f := C),
    ← integral_sub (Integrable.mul_const (int_mid ha) _) (Integrable.mul_const (int_mid hc) _)]
  refine abs_mid ((ha.mul continuous_const).sub (hc.mul continuous_const)) ?_
  intro x hx
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (Integrable.const_mul (int_mid hb) _) (Integrable.const_mul (int_mid hd) _)]
  exact abs_mid ((continuous_const.mul hb).sub (continuous_const.mul hd)) (h x hx)

def row (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) := ∫ y in middle, u y * density F x y

theorem row_cont (p : Patch F) (hh : Continuous h) : Continuous (row F h) :=
  Joint.inner (F := fun x y => h y * density F x y)
    ((hh.comp continuous_snd).mul (density_joint p)) _ _

def pairMoment (F : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) := ∫ x in middle, u x * row F v x

theorem det_bound (p : Patch F) (t : Test h H) :
    |pairMoment F h h * pairMoment F 1 1 - pairMoment F h 1 * pairMoment F 1 h| ≤
      (H^2 * (8 * Real.exp 2)) * Real.sqrt (energy F * energy (fun x y => F y x)) := by
  let C := (8 * Real.exp 2) * Real.sqrt (energy F * energy (fun x y => F y x))
  have hc : 0 ≤ C := by unfold C; positivity
  have hp (x) (hx : x ∈ middle) : |h x| ≤ H :=
    t.bdd x ((in_box.mp hx).trans (by norm_num))
  have ho : Continuous (1 : ℝ → ℝ) := continuous_const
  have hr := row_cont p t.cont
  have h1 := row_cont p ho
  have hH := t.pos
  refine det_integral (t.cont.mul hr) (ho.mul h1) (t.cont.mul h1) (ho.mul hr) ?_
  intro x hx y hy
  have hu : |row F h x * row F 1 y - row F 1 x * row F h y| ≤ H * C := by
    have hx' := Joint.fiber (density_joint p) x
    have hy' := Joint.fiber (density_joint p) y
    rw [mul_comm (row F 1 x)]
    refine det_integral (t.cont.mul hx') (ho.mul hy') (t.cont.mul hy') (ho.mul hx') ?_
    · intro u hu v hv
      simp only [Pi.mul_apply,Pi.one_apply,one_mul]
      rw [show h u * density F x u * density F y v - h u * density F y u * density F x v =
        h u * (density F x u * density F y v - density F y u * density F x v) by ring,abs_mul]
      exact mul_le_mul (hp _ hu) (density_det p hx hy hu hv) (abs_nonneg _) hH.le
  simp only [Pi.mul_apply,Pi.one_apply,one_mul]
  rw [show h x * row F h x * row F 1 y - h x * row F 1 x * row F h y =
    h x * (row F h x * row F 1 y - row F 1 x * row F h y) by ring,abs_mul]
  exact (mul_le_mul (hp _ hx) hu (abs_nonneg _) hH.le).trans_eq (by unfold C; ring)

end Diagonal.CompactTests

