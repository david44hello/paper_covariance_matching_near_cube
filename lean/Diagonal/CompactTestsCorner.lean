-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsMixed
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


variable {F : ℝ → ℝ → ℝ} {a b c d h k : ℝ}

theorem cross_joint (p : Joint F) {u v w z : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hz : Continuous z) :
    Continuous fun x => cross F (u x) (v x) (w x) (z x) :=
  ((Joint.comp p hv hz).sub (Joint.comp p hv hw)).sub
    ((Joint.comp p hu hz).sub (Joint.comp p hu hw))

theorem average_cross (p : Patch F) (ha : a ∈ middle) (hb : b ∈ middle)
    (hc : c ∈ middle) (hd : d ∈ middle) (hab : a ≤ b) (hcd : c ≤ d)
    (hh : h ∈ Icc (0:ℝ) (1/64)) (hk : k ∈ Icc (0:ℝ) (1/64)) :
    |boxInt (-k) k (-h) h (fun v u => cross F (a+u) (b+u) (c+v) (d+v))| ≤
      256 * h^2 * energy F + 256 * k^2 * energy (fun x y => F y x) := by
  let G := fun x y => cross F (x-h) (x+h) (y-k) (y+k)
  have hG : Joint G := by
    unfold Joint G Function.uncurry
    apply cross_joint p.cont <;> fun_prop
  rw [← box_transfer p.cont hab hcd hh.1 hk.1]
  have h1 := diff_joint p.cont (2*h)
  have h2 := diff_joint p.swap.cont (2*k)
  have h3 : Joint (fun x y => diff (fun t => F t y) x (2*h) + diff (F x) y (2*k)) :=
    h1.add (Joint.swap h2)
  refine (box_abs hG).trans ((box_mono (show Joint (fun x y => |G x y|) from hG.abs) h3 ?_).trans ?_)
  · intro x hx y hy
    exact mixed_local p (Icc_subset_Icc ha.1 hb.2 hx) (Icc_subset_Icc hc.1 hd.2 hy) hh hk
  rw [box_add h1 (Joint.swap h2),box_swap (Joint.swap h2)]
  exact add_le_add (box_gap p ha hb hc hd hab hh) (box_gap p.swap hc hd ha hb hcd hk)


theorem cross_scaled (p : Patch F) (ha : a ∈ middle) (hb : b ∈ middle)
    (hc : c ∈ middle) (hd : d ∈ middle) (hab : a ≤ b) (hcd : c ≤ d)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * v * |cross F a b c d| ≤
      64 * (u^2 * energy F + v^2 * energy (fun x y => F y x)) := by
  let T := fun s t => cross F (a+t) (b+t) (c+s) (d+s)
  have hT : Joint T := by
    unfold Joint T Function.uncurry
    apply cross_joint p.cont <;> fun_prop
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / (u*v)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp
    (hT.continuousAt (x := ((0,0):ℝ × ℝ))) r hr
  let z := min (δ/2) (1/64) / (u+v)
  have hz : 0 < z := by unfold z; positivity
  have he : z*(u+v) = min (δ/2) (1/64) := div_mul_cancel₀ _ (by positivity)
  have h1 : z*u ≤ min (δ/2) (1/64) := by nlinarith
  have h2 : z*v ≤ min (δ/2) (1/64) := by nlinarith
  let h := z*u
  let k := z*v
  have hh : h ∈ Icc (0:ℝ) (1/64) := ⟨mul_nonneg hz.le hu.le,h1.trans (min_le_right _ _)⟩
  have hk : k ∈ Icc (0:ℝ) (1/64) := ⟨mul_nonneg hz.le hv.le,h2.trans (min_le_right _ _)⟩
  have hnear (s) (hs : s ∈ Icc (-k) k) (t) (ht : t ∈ Icc (-h) h) :
      |T s t - cross F a b c d| < r := by
    have hs' : |s| < δ := (abs_le.mpr hs).trans_lt
      ((h2.trans (min_le_left _ _)).trans_lt (by linarith))
    have ht' : |t| < δ := (abs_le.mpr ht).trans_lt
      ((h1.trans (min_le_left _ _)).trans_lt (by linarith))
    have hnear' := hcont (x := (s,t)) (by
      rw [Prod.dist_eq,max_lt_iff]
      simpa only [Real.dist_eq, sub_zero] using And.intro hs' ht')
    simpa only [Real.dist_eq,T,Function.uncurry,add_zero] using hnear'
  have hl := box_mono (F := fun _ _ => cross F a b c d - r) (G := T)
    continuous_const hT (a := -k) (b := k) (c := -h) (d := h)
    (fun s hs t ht => by linarith [(abs_lt.mp (hnear s hs t ht)).1])
  have hu' := box_mono (G := fun _ _ => cross F a b c d + r) (F := T)
    hT continuous_const (a := -k) (b := k) (c := -h) (d := h)
    (fun s hs t ht => by linarith [(abs_lt.mp (hnear s hs t ht)).2])
  rw [box_const _ (neg_le_self hk.1) (neg_le_self hh.1)] at hl hu'
  have hm : |boxInt (-k) k (-h) h T| ≤
      256 * h^2 * energy F + 256 * k^2 * energy (fun x y => F y x) :=
    average_cross p ha hb hc hd hab hcd hh hk
  have he' : r*(u*v) = ε := div_mul_cancel₀ _ (by positivity)
  have h3 := congrArg (fun w => z^2*w) he'
  rw [abs_le] at hm
  apply le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
  unfold h k at hl hu' hm
  rcases le_total 0 (cross F a b c d) with h0|h0
  · rw [abs_of_nonneg h0]
    linarith only [hl,hm.2,h3]
  rw [abs_of_nonpos h0]
  linarith only [hu',hm.1,h3]

theorem cross_ordered (p : Patch F) (ha : a ∈ middle) (hb : b ∈ middle)
    (hc : c ∈ middle) (hd : d ∈ middle) (hab : a ≤ b) (hcd : c ≤ d) :
    |cross F a b c d| ≤ 128 * Real.sqrt (energy F * energy (fun x y => F y x)) := by
  let X := energy F
  let Y := energy (fun x y => F y x)
  have hx : 0 ≤ X := energy_nn p
  have hy : 0 ≤ Y := energy_nn p.swap
  let g := fun r : ℝ => 128 * Real.sqrt ((X+r)*(Y+r))
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (128 * Real.sqrt (X*Y))) := by
    simpa [g] using (hg.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let u := Real.sqrt (Y+r)
  let v := Real.sqrt (X+r)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hu' : Y ≤ u^2 := by unfold u; rw [Real.sq_sqrt (by positivity)]; linarith
  have hv' : X ≤ v^2 := by unfold v; rw [Real.sq_sqrt (by positivity)]; linarith
  have he : g r = 128 * (v*u) := by
    unfold g v u
    rw [Real.sqrt_mul (by positivity)]
  rw [he]
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  refine (cross_scaled p ha hb hc hd hab hcd hu hv).trans ?_
  change 64 * (u^2 * X + v^2 * Y) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg v),
    mul_le_mul_of_nonneg_left hv' (sq_nonneg u)]

theorem cross_bound (p : Patch F) (ha : a ∈ middle) (hb : b ∈ middle)
    (hc : c ∈ middle) (hd : d ∈ middle) :
    |cross F a b c d| ≤ 128 * Real.sqrt (energy F * energy (fun x y => F y x)) := by
  rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
  · exact cross_ordered p ha hb hc hd hab hcd
  · rw [show cross F a b c d = -cross F a b d c by unfold cross; ring,abs_neg]
    exact cross_ordered p ha hb hd hc hab hcd
  · rw [show cross F a b c d = -cross F b a c d by unfold cross; ring,abs_neg]
    exact cross_ordered p hb ha hc hd hab hcd
  · rw [show cross F a b c d = cross F b a d c by unfold cross; ring]
    exact cross_ordered p hb ha hd hc hab hcd

end Diagonal.CompactTests

