-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsPure
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


variable {F G : ℝ → ℝ → ℝ} {a b c d h k : ℝ}

def boxInt (a b c d : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫ x in Icc a b, ∫ y in Icc c d, F x y

abbrev Joint (F : ℝ → ℝ → ℝ) := Continuous (Function.uncurry F)

theorem Joint.comp {X : Type} [TopologicalSpace X] (p : Joint F)
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => F (u x) (v x)) :=
  Continuous.comp p (hu.prodMk hv)

theorem Joint.inner (p : Joint F) (c d : ℝ) :
    Continuous (fun x => ∫ y in Icc c d, F x y) :=
  continuous_parametric_integral_of_continuous p isCompact_Icc

theorem Joint.swap (p : Joint F) : Joint (fun x y => F y x) := Continuous.comp p continuous_swap

theorem Joint.fiber (p : Joint F) (x : ℝ) : Continuous (F x) :=
  Joint.comp p continuous_const continuous_id

theorem box_swap (p : Joint F) :
    boxInt a b c d F = boxInt c d a b (fun x y => F y x) := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem box_mono (p : Joint F) (q : Joint G)
    (hh : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x y ≤ G x y) :
    boxInt a b c d F ≤ boxInt a b c d G := by
  apply setIntegral_mono_on (Joint.inner p c d).continuousOn.integrableOn_Icc
    (Joint.inner q c d).continuousOn.integrableOn_Icc measurableSet_Icc
  exact fun x hx => setIntegral_mono_on (Joint.fiber p x).continuousOn.integrableOn_Icc
    (Joint.fiber q x).continuousOn.integrableOn_Icc measurableSet_Icc (hh x hx)

theorem box_add (p : Joint F) (q : Joint G) :
    boxInt a b c d (fun x y => F x y + G x y) = boxInt a b c d F + boxInt a b c d G := by
  have he (x) : (∫ y in Icc c d, F x y + G x y) =
      (∫ y in Icc c d, F x y) + ∫ y in Icc c d, G x y :=
    integral_add (Joint.fiber p x).continuousOn.integrableOn_Icc
      (Joint.fiber q x).continuousOn.integrableOn_Icc
  unfold boxInt
  simp_rw [he]
  exact integral_add (Joint.inner p c d).continuousOn.integrableOn_Icc
    (Joint.inner q c d).continuousOn.integrableOn_Icc

theorem box_const (u : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    boxInt a b c d (fun _ _ => u) = (b-a)*((d-c)*u) := by
  simp [boxInt,smul_eq_mul,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr hcd)]

theorem box_abs (p : Joint F) :
    |boxInt a b c d F| ≤ boxInt a b c d (fun x y => |F x y|) := by
  have h : Joint (fun x y => |F x y|) := p.abs
  refine abs_integral_le_integral_abs.trans (integral_mono
    (Integrable.abs (Joint.inner p c d).continuousOn.integrableOn_Icc)
    (Joint.inner h c d).continuousOn.integrableOn_Icc ?_)
  exact fun _ => abs_integral_le_integral_abs

theorem transfer_Icc {f : ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b) (hh : 0 ≤ h) :
    (∫ x in Icc a b, f (x+h) - f (x-h)) =
      ∫ u in lineBox h, f (b+u) - f (a+u) := by
  unfold lineBox
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le (neg_le_self hh)]
  simpa only [sub_eq_add_neg] using shift_transfer hf a b (-h) h

def cross (F : ℝ → ℝ → ℝ) (a b c d : ℝ) := (F b d - F b c) - (F a d - F a c)

theorem box_transfer (p : Joint F) (hab : a ≤ b) (hcd : c ≤ d) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    boxInt a b c d (fun x y => cross F (x-h) (x+h) (y-k) (y+k)) =
      boxInt (-k) k (-h) h (fun v u => cross F (a+u) (b+u) (c+v) (d+v)) := by
  let G := fun x v => (F (x+h) (d+v) - F (x+h) (c+v)) -
    (F (x-h) (d+v) - F (x-h) (c+v))
  have hc : Joint G := by
    unfold Joint Function.uncurry G
    exact ((Joint.comp p (by fun_prop) (by fun_prop)).sub (Joint.comp p (by fun_prop) (by fun_prop))).sub
      ((Joint.comp p (by fun_prop) (by fun_prop)).sub (Joint.comp p (by fun_prop) (by fun_prop)))
  have he (x) : (∫ y in Icc c d, cross F (x-h) (x+h) (y-k) (y+k)) =
      ∫ v in Icc (-k) k, G x v := by
    have ht := transfer_Icc (f := fun y => F (x+h) y - F (x-h) y)
      ((Joint.fiber p _).sub (Joint.fiber p _)) hcd hk
    convert ht using 1
    · exact integral_congr_ae (Eventually.of_forall fun y => by unfold cross; ring)
    exact integral_congr_ae (Eventually.of_forall fun v => by unfold G; ring)
  unfold boxInt
  simp_rw [he]
  change boxInt a b (-k) k G = _
  rw [box_swap hc]
  exact integral_congr_ae (Eventually.of_forall fun v =>
    transfer_Icc (f := fun x => F x (d+v) - F x (c+v))
      ((Joint.fiber (Joint.swap p) _).sub (Joint.fiber (Joint.swap p) _)) hab hh)


theorem mixed_local (p : Patch F) {x y : ℝ} (hx : x ∈ middle) (hy : y ∈ middle)
    (hh : h ∈ Icc (0:ℝ) (1/64)) (hk : k ∈ Icc (0:ℝ) (1/64)) :
    |cross F (x-h) (x+h) (y-k) (y+k)| ≤
      diff (fun t => F t y) x (2*h) + diff (F x) y (2*k) := by
  have aux {r s : ℝ} (hr : r ∈ middle) (hs : s ∈ Icc (0:ℝ) (1/64)) :
      r ∈ outer ∧ r+s ∈ outer ∧ r-s ∈ outer ∧ r+2*s ∈ outer ∧ r-2*s ∈ outer := by
    unfold middle lineBox at hr
    unfold outer lineBox
    simp only [mem_Icc] at *
    and_intros <;> linarith
  obtain ⟨hx0,hx1,hx2,hx3,hx4⟩ := aux hx hh
  obtain ⟨hy0,hy1,hy2,hy3,hy4⟩ := aux hy hk
  have h1 := p.half hx3 hy0 hx0 hy3
  have h2 := p.half hx4 hy0 hx0 hy4
  have h3 := p.half hx3 hy0 hx0 hy4
  have h4 := p.half hx4 hy0 hx0 hy3
  have h5 := p.half hx1 hy1 hx2 hy2
  have h6 := p.half hx1 hy2 hx2 hy1
  have e1 (x h : ℝ) : (x+2*h+x)/2 = x+h := by ring
  have e2 (x h : ℝ) : (x-2*h+x)/2 = x-h := by ring
  have e3 (x h : ℝ) : (x+(x+2*h))/2 = x+h := by ring
  have e4 (x h : ℝ) : (x+(x-2*h))/2 = x-h := by ring
  have e5 (x h : ℝ) : (x+h+(x-h))/2 = x := by ring
  have e6 (x h : ℝ) : (x-h+(x+h))/2 = x := by ring
  simp only [e1,e2,e3,e4,e5,e6] at h1 h2 h3 h4 h5 h6
  have h7 := convex_gap (p.swap.cv hy0) hx4 hx3
  have h8 := convex_gap (p.cv hx0) hy4 hy3
  simp only [diff,cross,abs_le] at h7 h8 ⊢
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,h7,h8]

theorem diff_joint (p : Joint F) (h : ℝ) :
    Joint (fun x y => diff (fun u => F u y) x h) := by
  unfold Joint Function.uncurry diff
  exact ((Joint.comp p (by fun_prop) (by fun_prop)).add
    (Joint.comp p (by fun_prop) (by fun_prop))).sub
    (continuous_const.mul (Joint.comp p (by fun_prop) (by fun_prop)))

theorem box_gap (p : Patch F) (ha : a ∈ middle) (hb : b ∈ middle)
    (hc : c ∈ middle) (hd : d ∈ middle) (hab : a ≤ b)
    (hh : h ∈ Icc (0:ℝ) (1/64)) :
    boxInt a b c d (fun x y => diff (fun u => F u y) x (2*h)) ≤ 256 * h^2 * energy F := by
  have hj := diff_joint p.cont (2*h)
  rw [box_swap hj]
  have hsub : Icc c d ⊆ square := Icc_subset_Icc (by linarith [hc.1]) (by linarith [hd.2])
  let g := fun y => diff (fun x => F x y) 0 (9/16)
  have hi : IntegrableOn g square := (diff_cont p _ _).continuousOn.integrableOn_Icc
  have hmono : (∫ y in Icc c d, g y) ≤ energy F := by
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem (show MeasurableSet square from measurableSet_Icc)] with y hy
    exact diff_nn p hy
  refine le_trans (setIntegral_mono_on
    (Joint.inner (Joint.swap hj) a b).continuousOn.integrableOn_Icc
    (Integrable.const_mul (hi.mono_set hsub) (256*h^2)) measurableSet_Icc ?_) ?_
  · intro y hy
    have hv : ConvexOn ℝ (lineBox (9/16)) (fun x => F x y) :=
      (p.swap.cv (sq_out (hsub hy))).subset (fun _ h => sq_out h) (convex_Icc _ _)
    have he := integrated_gap (p.swap.at_x y) hv (h := 2*h) (by linarith [hh.1])
      (by linarith [ha.1,hh.2]) (by linarith [hb.2,hh.2]) hab
    exact he.trans_eq (by unfold g; ring)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

end Diagonal.CompactTests

