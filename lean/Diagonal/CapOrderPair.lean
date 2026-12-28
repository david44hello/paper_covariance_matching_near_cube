-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderDensity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

/-- Unnormalised integral on the two free coordinates. -/
def L (g : ℝ → ℝ → ℝ) := ∫ x, ∫ y, g x y ∂J ∂J
def W (x : ℝ) := 1 - x^2

theorem square_int {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Integrable (Function.uncurry g) (J.prod J) := by
  rw [J,Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem swap {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    L g = L (fun x y => g y x) := integral_integral_swap (square_int hg)

theorem average {g h : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (hh : Continuous (Function.uncurry h))
    (hp : ∀ x ∈ I, ∀ y ∈ I, g x y + g y x ≤ h x y + h y x) :
    L g ≤ L h := by
  have aux (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
      (∫ z, (f z.1 z.2 + f z.2 z.1) ∂J.prod J) = L f + L f := by
    have hc : Continuous (Function.uncurry (fun (x y : ℝ) => f y x)) :=
      hf.comp continuous_swap
    change (∫ z, Function.uncurry f z + Function.uncurry (fun x y => f y x) z ∂J.prod J) = _
    rw [integral_add (square_int hf) (square_int hc), integral_prod _ (square_int hf),
      integral_prod _ (square_int hc)]
    exact congrArg (L f + ·) (swap hf).symm
  have hgc : Continuous (Function.uncurry (fun (x y : ℝ) => g y x)) := hg.comp continuous_swap
  have hhc : Continuous (Function.uncurry (fun (x y : ℝ) => h y x)) := hh.comp continuous_swap
  have h := integral_mono_ae ((square_int hg).add (square_int hgc))
    ((square_int hh).add (square_int hhc)) (by
      rw [J, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
      exact hp _ hz.1 _ hz.2)
  have ht := (aux g hg).symm.le.trans (h.trans (aux _ hh).le)
  linarith

theorem ibp {F u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ x, HasDerivAt F (u x - v x) x) (he : F 1 = F (-1)) :
    (∫ x, u x ∂J) = ∫ x, v x ∂J := by
  rw [← sub_eq_zero, ← integral_sub hu.integrableOn_Icc hv.integrableOn_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((hu.sub hv).intervalIntegrable _ _),
    he,sub_self]

theorem one_step {f g : ℝ → ℝ} (hc : Continuous f) (hg : Continuous g)
    (hd : ∀ y, HasDerivAt f (-g y) y) :
    (∫ y, y*f y ∂J) = ∫ y, -(W y * g y)/2 ∂J := by
  apply ibp (F:=fun y => -W y*f y/2) (by fun_prop) (by unfold W; fun_prop) _ (by norm_num [W])
  intro y
  convert! (((((hasDerivAt_id' y).pow 2).const_sub 1).neg.mul (hd y)).div_const 2) using 1
  simp only [W,Pi.neg_apply,Pi.pow_apply]
  ring

theorem two_step {f g h : ℝ → ℝ} (hc : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ y, HasDerivAt f (-g y) y) (hd' : ∀ y, HasDerivAt g (-h y) y) :
    (∫ y, (3*y^2-1)*f y ∂J) = ∫ y, W y^2 * h y / 4 ∂J := by
  have hw (y : ℝ) : HasDerivAt W (-(2*y)) y := by
    simpa [W] using! ((hasDerivAt_id' y).pow 2).const_sub 1
  trans ∫ y, -(y*W y*g y) ∂J
  · apply ibp (F:=fun y => -(y*W y*f y)) (by fun_prop) (by unfold W; fun_prop) _
      (by norm_num [W])
    intro y
    convert! (((hasDerivAt_id' y).mul (hw y)).mul (hd y)).neg using 1
    simp only [W,Pi.mul_apply]
    ring
  apply ibp (F:=fun y => W y^2*g y/4) (by unfold W; fun_prop) (by unfold W; fun_prop) _
    (by norm_num [W])
  intro y
  convert! (((hw y).pow 2).mul (hd' y)).div_const 4 using 1
  simp only [Pi.pow_apply]
  ring


def D (n : ℕ) (b : ℝ) := L (fun x y => W y^2 * ddP n (b-x-y) / 4) / 2
def B (n : ℕ) (b : ℝ) := L (fun x y => 3 * W x * W y * ddP n (b-x-y) / 4) / 2

theorem P_dx (hn : 2 ≤ n) (a x : ℝ) :
    HasDerivAt (fun y => P n (a-y)) (-dP n (a-x)) x := by
  simpa [Function.comp_def] using! (P_deriv hn (a-x)).comp x ((hasDerivAt_id' x).const_sub a)

theorem dP_dx (hn : 3 ≤ n) (a x : ℝ) :
    HasDerivAt (fun y => dP n (a-y)) (-ddP n (a-x)) x := by
  simpa [Function.comp_def] using! (dP_deriv hn (a-x)).comp x ((hasDerivAt_id' x).const_sub a)

theorem ddP_dx (hn : 4 ≤ n) (a x : ℝ) :
    HasDerivAt (fun y => ddP n (a-y)) (-dddP n (a-x)) x := by
  simpa [Function.comp_def] using! (ddP_deriv hn (a-x)).comp x ((hasDerivAt_id' x).const_sub a)

theorem D_eq (hn : 3 ≤ n) (b : ℝ) :
    L (fun x y => (3*y^2-1)*P n (b-x-y)) / 2 = D n b := by
  have h := P_cont (by omega : 0 < n)
  have h1 := dP_cont (by omega : 2 ≤ n)
  have h2 := ddP_cont hn
  unfold D L
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  exact two_step (g:=fun y => dP n (b-x-y)) (by fun_prop) (by fun_prop) (by fun_prop)
    (P_dx (by omega) (b-x)) (dP_dx hn (b-x))

theorem B_eq (hn : 3 ≤ n) (b : ℝ) :
    L (fun x y => 3*x*y*P n (b-x-y)) / 2 = B n b := by
  have h := P_cont (by omega : 0 < n)
  have h1 := dP_cont (by omega : 2 ≤ n)
  have h2 := ddP_cont hn
  unfold B
  congr 1
  trans L (fun x y => 3*x * (-(W y * dP n (b-x-y))/2))
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have he := one_step (f:=fun y => P n (b-x-y)) (g:=fun y => dP n (b-x-y))
      (by fun_prop) (by fun_prop) (P_dx (by omega) (b-x))
    simp only [mul_assoc (3*x), integral_const_mul, he]
  rw [swap (g:=fun x y => 3*x * (-(W y * dP n (b-x-y))/2)) (by
    unfold Function.uncurry W; fun_prop), swap (g:=fun x y => 3 * W x * W y * ddP n (b-x-y) / 4)
      (by unfold Function.uncurry W; fun_prop)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he := one_step (f:=fun y => dP n (b-x-y)) (g:=fun y => ddP n (b-x-y))
    (by fun_prop) (by fun_prop) (dP_dx hn (b-x))
  have hA (y : ℝ) : 3*y * (-(W x * dP n (b-y-x))/2) =
      (-3*W x/2)*(y*dP n (b-x-y)) := by rw [sub_right_comm]; ring
  have hB (y : ℝ) : 3 * W y * W x * ddP n (b-y-x) / 4 =
      (-3*W x/2)*(-(W y * ddP n (b-x-y))/2) := by rw [sub_right_comm]; ring
  simp only [hA,hB,integral_const_mul,he]

theorem B_le (hn : 3 ≤ n) {b : ℝ} (hb : 3 ≤ b) : B n b ≤ 3*D n b := by
  have h := ddP_cont hn
  rw [D,B, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold L
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul (3:ℝ)]
  apply average (by unfold Function.uncurry W; fun_prop) (by unfold Function.uncurry W; fun_prop)
  intro x hx y hy
  have hnn := ddP_nn hn (x:=b-x-y) (by linarith [hx.2,hy.2])
  rw [show b-y-x = b-x-y by ring]
  linarith only [mul_nonneg (sq_nonneg (W x - W y)) hnn]


def skew (n : ℕ) (b x y : ℝ) :=
  (W x * W y - 2*y*(y-x)*W x)*ddP n (b-x-y) -
    W x * W y * (y-x)*dddP n (b-x-y)

theorem D_le (hn : 4 ≤ n) {b : ℝ} (hb : 3 ≤ b) : D n b ≤ B n b := by
  have h := ddP_cont (by omega : 3 ≤ n)
  have h' := dddP_cont hn
  let g := fun x y => W y^2 * ddP n (b-x-y) / 4
  have he : L g = L (fun x y => g x y + skew n b x y / 4) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    symm
    apply ibp (F:=fun y => W x * W y * (y-x) * ddP n (b-x-y) / 4)
      (by unfold g skew W; fun_prop) (by unfold g W; fun_prop) _ (by norm_num [W])
    intro y
    have hw : HasDerivAt W (-(2*y)) y := by
      simpa [W] using! ((hasDerivAt_id' y).pow 2).const_sub 1
    convert! ((((hw.const_mul (W x)).mul ((hasDerivAt_id' y).sub_const x)).mul
      (ddP_dx hn (b-x) y)).div_const 4) using 1
    simp only [skew,Pi.mul_apply]
    ring
  unfold D B
  rw [he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply average (by unfold Function.uncurry g skew W; fun_prop)
    (by unfold Function.uncurry W; fun_prop)
  intro x hx y hy
  have hnn := ddP_nn (by omega : 3 ≤ n) (x:=b-x-y) (by linarith [hx.2,hy.2])
  have hw (z : ℝ) (hz : z ∈ I) : 0 ≤ W z := by
    unfold W
    nlinarith [hz.1,hz.2]
  have h1 := mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) hnn
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg (x-y)) (add_nonneg (hw x hx) (hw y hy))) hnn
  unfold g skew
  rw [show b-y-x = b-x-y by ring]
  unfold W at *
  linarith only [h1,h2]

end Diagonal.Transition.CapOrder
