-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


/-! A finite difference proof of the mixed derivative bound for continuous
convex potentials. No differentiability of the potential is needed. -/
def diff (f : ℝ → ℝ) (x h : ℝ) := f (x+h) + f (x-h) - 2*f x

def lineBox (r : ℝ) := Icc (-r) r

theorem in_box {x r : ℝ} : x ∈ lineBox r ↔ |x| ≤ r := abs_le.symm

theorem convex_gap {f : ℝ → ℝ} {L : ℝ} (hf : ConvexOn ℝ (lineBox L) f)
    {x h : ℝ} (hl : x-h ∈ lineBox L) (hu : x+h ∈ lineBox L) : 0 ≤ diff f x h := by
  have hh := hf.2 hl hu (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show 1/2 * (x-h) + 1/2 * (x+h) = x by ring] at hh
  unfold diff
  linarith

theorem gap_mono {f : ℝ → ℝ} {L z w : ℝ} (hf : ConvexOn ℝ (lineBox L) f)
    (hw : |z| ≤ w) (hl : w ≤ L) :
    diff f 0 z ≤ diff f 0 w := by
  have h0 := (abs_nonneg z).trans hw
  have hp : w ∈ lineBox L := in_box.mpr (by rwa [abs_of_nonneg h0])
  have hn : -w ∈ lineBox L := in_box.mpr (by rwa [abs_neg,abs_of_nonneg h0])
  rw [abs_le] at hw
  simp only [diff,zero_add,zero_sub]
  rcases hw.1.eq_or_lt with he|he
  · rw [← he,neg_neg,add_comm (f w)]
  rcases hw.2.eq_or_lt with he'|he'
  · rw [he']
  have h1 := hf.secant_mono_aux1 hn hp he he'
  have h2 := hf.secant_mono_aux1 hn hp (neg_lt_neg he') (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < w by linarith)
  linarith only [h1,h2]

theorem shift_transfer {f : ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    (∫ x in a..b, f (x+d) - f (x+c)) = ∫ u in c..d, f (b+u) - f (a+u) := by
  have h (u v : ℝ) : (∫ x in u..v, f x) =
      (∫ x in (0:ℝ)..v, f x) - ∫ x in (0:ℝ)..u, f x :=
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  rw [intervalIntegral.integral_sub (by exact (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      (by exact (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_sub (by exact (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      (by exact (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_add_left]
  rw [h (a+d) (b+d),h (a+c) (b+c),h (b+c) (b+d),h (a+c) (a+d)]
  ring

theorem integrated_gap {f : ℝ → ℝ} {L a b h : ℝ} (hc : Continuous f)
    (hf : ConvexOn ℝ (lineBox L) f)
    (hh : 0 ≤ h) (ha : -L+1/32 ≤ a-h) (hb : b+h ≤ L-1/32) (hab : a ≤ b) :
    (∫ x in Icc a b, diff f x h) ≤ 64 * h^2 * diff f 0 L := by
  have hL : 0 < L := by linarith
  have hp : L ∈ lineBox L := ⟨by linarith,le_rfl⟩
  have hn : -L ∈ lineBox L := ⟨le_rfl,by linarith⟩
  have hn0 : 0 ≤ diff f 0 L := convex_gap hf (by simpa using hn) (by simpa using hp)
  let m := (f L - f (-L))/(2*L)
  have hm : 2*L*m = f L - f (-L) := mul_div_cancel₀ _ (by positivity)
  have height (x : ℝ) (hx : -L < x) (hx' : x < L) :
      f L - f x - (L-x)*m ≤ diff f 0 L := by
    have h1 := hf.secant_mono_aux1 hn hp (neg_lt_neg hx') (by linarith : -x < L)
    have h2 := convex_gap hf (x := 0) (h := x) (by
      simp only [zero_sub]; exact ⟨by linarith,by linarith⟩)
      (by simp only [zero_add]; exact ⟨hx.le,hx'.le⟩)
    simp only [diff,zero_add,zero_sub] at *
    apply le_of_mul_le_mul_left _ hL
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hL.le,
      congrArg (fun z => (L-x)*z) hm]
  have slope (x y : ℝ) (hx : -L+1/32 ≤ x) (hy : y ≤ L-1/32) (he : x ≤ y) :
      |f y - f x - (y-x)*m| ≤ 32 * (y-x) * diff f 0 L := by
    rcases he.eq_or_lt with he|he
    · simp [he]
    have h1 := hf.secant_mono_aux1 (x := x) ⟨by linarith,by linarith⟩ hp he (by linarith)
    have h2 := hf.secant_mono_aux1 hn (z := y) ⟨by linarith,by linarith⟩ (by linarith) he
    have h3 := height x (by linarith) (by linarith)
    have h4 := height y (by linarith) (by linarith)
    have h5 : 0 ≤ (y-x)*diff f 0 L := mul_nonneg (sub_nonneg.mpr he.le) hn0
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < y+L by linarith)
      linarith only [h2,mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr he.le),
        mul_le_mul_of_nonneg_right (show 1/32 ≤ y+L by linarith) h5,
        congrArg (fun z => (y-x)*z) hm]
    apply le_of_mul_le_mul_left _ (show 0 < L-x by linarith)
    linarith only [h1,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr he.le),
      mul_le_mul_of_nonneg_right (show 1/32 ≤ L-x by linarith) h5]
  let g := fun x => f x - f (x-h)
  have hg : Continuous g := hc.sub (hc.comp (continuous_id.sub continuous_const))
  have hd : (fun x => diff f x h) = fun x => g (x+h) - g (x+0) := by
    ext x
    simp only [diff,g,add_sub_cancel_right,add_zero]
    ring
  rw [integral_Icc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    hd,shift_transfer hg]
  refine le_trans (intervalIntegral.integral_mono_on hh
    ((hg.comp (continuous_const.add continuous_id)).sub
      (hg.comp (continuous_const.add continuous_id)) |>.intervalIntegrable _ _)
    (intervalIntegrable_const (c := 64 * h * diff f 0 L)) ?_) ?_
  · intro x hx
    have h1 := (abs_le.mp (slope (a+x-h) (a+x) (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith))).1
    have h2 := (abs_le.mp (slope (b+x-h) (b+x) (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith))).2
    dsimp only [g]
    linarith only [h1,h2]
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

end Diagonal.CompactTests
