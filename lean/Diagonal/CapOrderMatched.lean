-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderLimit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

theorem dc_ec {g : Density n} (hl : IsLaw g) (hi : Isotropic g)
    (he : 1 - dc g = min 1 (Real.exp (G g / 2)) * bestSurvival g)
    (hg : 0 ≤ G g) : dc g = ec g := by
  rw [min_eq_left (Real.one_le_exp_iff.mpr (by positivity)), one_mul,
    survival_escape hl hi] at he
  linarith

variable {C p s : ℝ}

theorem Good.depth_log (h : Good n p s) :
    min (n:ℝ) (Real.log (Real.exp 1 / p)) ≤ 2 * depth n p := by
  rw [depth,Real.log_div (Real.exp_pos _).ne' h.pos.ne',Real.log_exp,one_div,Real.log_inv,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  have hl := h.large.trans (show depth n p ≤ Real.log (1/p) from min_le_right _ _)
  rw [one_div,Real.log_inv] at hl
  exact le_min ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    ((min_le_right _ _).trans (by linarith))

theorem Good.matched_nonneg (h : Good n p s) : 0 ≤ matchedOrder n p := by
  have hp := h.pos
  have hx := h.small
  unfold matchedOrder
  refine le_min zero_le_one (mul_nonneg (by positivity) (le_min (by positivity) ?_))
  exact Real.log_nonneg ((one_le_div hp).mpr (by linarith [Real.add_one_le_exp 1]))

theorem Good.row_scale (h : Good n p s) {P : Frame n} (he : mat P * (mat P)ᵀ = M n s) :
    Real.sqrt n * order n p ≤ 6400 * Match.rows (mat P - 1) := by
  have h1 := rows_defect (lt_of_lt_of_le (by norm_num) h.dim) P
  rw [he] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h.loss (Real.sqrt_nonneg n)]

theorem Good.frame_lower (h : Good n p s) (hC : 0 < C) (hr : LocalRows C)
    (B : Frame n) (hm : Matched (raw n s) B) :
    matchedOrder n p ≤ (12800*C) * (p + tv (raw n s) (reference B)) := by
  have hp := h.pos
  obtain ⟨P,he,hr'⟩ := hr (lt_of_lt_of_le (by norm_num) h.dim) B
  have hb := h.row_scale (gram_eq hm he)
  have hu := mul_le_mul_of_nonneg_left h.depth_log
    (show 0 ≤ Real.sqrt n * p by positivity)
  calc
    _ ≤ 12800 * min 1 (Match.rows (mat P - 1)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 12800)]
      unfold matchedOrder
      unfold order at hb
      unfold depth at hu
      exact le_min ((min_le_left _ _).trans (by norm_num))
        ((min_le_right _ _).trans (by linarith only [hu,hb]))
    _ ≤ _ := by
      rw [mul_assoc (12800:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (hr'.trans (mul_le_mul_of_nonneg_left (triangle h.level h.mass B) hC.le)) (by norm_num)

variable {a t : ℕ → ℝ} {A : Basis} {f : Family}

theorem matched_large (ha : small a) (h : TwoCapFamily a t A f) (K : ℝ) :
    ∀ᶠ n in atTop, K*a n ≤ matchedOrder n (a n) := by
  have ht := ha.2.const_mul K
  rw [mul_zero] at ht
  filter_upwards [good ha h,(depth_top ha).eventually (eventually_ge_atTop K),
    ht.eventually_le_const zero_lt_one] with n hg hd hu
  have hn := hg.dim
  have hp := hg.pos
  have hs : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  apply le_min hu
  calc
    _ ≤ a n * depth n (a n) := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hd hp.le
    _ ≤ _ := by
      apply mul_le_mul (le_mul_of_one_le_left hp.le hs) _ (by linarith [hg.large]) (by positivity)
      apply min_le_min_left
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (Real.one_le_exp_iff.mpr zero_le_one) hp.le)

theorem matched_lower (hC : 0 < C) (hr : LocalRows C)
    (ha : small a) (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, (25600*C)⁻¹ * matchedOrder n (a n) ≤ dc (f n) ∧
      (25600*C)⁻¹ * matchedOrder n (a n) ≤ ec (f n) := by
  filter_upwards [good ha h,h,(cap_law h).2,gap_order ha h,matched_large ha h (25600*C)]
    with n hg hn hl hgap hm
  have he := dc_ec hl.1 hl.2.1 hl.2.2 ((by have := hg.nonneg; positivity :
    0 ≤ order n (a n)/20000).trans hgap.1)
  rw [← he,and_self]
  let := hl.1.hasMatch
  apply le_ciInf
  rintro ⟨B,hb⟩
  dsimp only
  rw [hn.2.2.2.2,linear_image_density] at hb ⊢
  have hh := hg.frame_lower hC hr _ (pull_match (caps_body n hg.level).1.isLaw _ _ hb)
  rw [tv_map,inv_mul_le_iff₀ (by positivity : 0 < 25600*C)]
  linarith only [hh,hm]

theorem depth_full (ha : small a)
    (hd : Tendsto (fun n : ℕ => Real.sqrt n * a n * Real.log (Real.exp 1 / a n)) atTop atTop) :
    ∀ᶠ n in atTop, Real.log (1 / a n) ≤ n := by
  have ht := CapScale.log_inv_atTop ha
  have hx : Tendsto (fun n => Real.log (1/a n) / Real.sqrt (1/a n)) atTop (𝓝 0) := by
    have hv : Tendsto (fun n => 1/a n) atTop atTop := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
        (show Tendsto a atTop (𝓝[>] (0:ℝ)) from
          tendsto_nhdsWithin_iff.mpr ⟨ha.2,ha.1.mono fun _ h => h.1⟩)
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Real.tendsto_sqrt_atTop.comp hv)).const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [ha.1] with n hn
    dsimp only [Function.comp_apply,id]
    rw [Real.log_sqrt (one_div_nonneg.mpr hn.1.le)]
    ring
  filter_upwards [ha.1,hx.eventually_le_const zero_lt_one,ht.eventually (eventually_ge_atTop 1),
    hd.eventually (eventually_ge_atTop 3)] with n hn hv hl hu
  have hp := hn.1
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt (1/a n)),one_mul] at hv
  by_contra! h
  have hs := Real.sqrt_le_sqrt (show (n:ℝ) ≤ 1/a n by linarith [Real.log_le_self (by positivity : 0 ≤ 1/a n)])
  have he : Real.log (Real.exp 1/a n) = 1 + Real.log (1/a n) := by
    rw [Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp,one_div,Real.log_inv]; ring
  rw [he] at hu
  have h' := mul_le_mul (mul_le_mul_of_nonneg_right hs hp.le)
    (show 1 + Real.log (1/a n) ≤ 2 * Real.sqrt (1/a n) by linarith)
    (by linarith) (by positivity)
  have h'' : Real.sqrt (1/a n)*a n*(2*Real.sqrt (1/a n)) = 2 := by
    rw [show ∀ x : ℝ, x*a n*(2*x) = 2*x^2*a n by intro;ring,Real.sq_sqrt (by positivity)]
    field_simp
  linarith

theorem diverges (ha : small a) (h : TwoCapFamily a t A f)
    (hd : Tendsto (fun n : ℕ => Real.sqrt n * a n * Real.log (Real.exp 1 / a n)) atTop atTop) :
    Tendsto (fun n : ℕ => Real.sqrt n * order n (a n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [good ha h,depth_full ha hd,hd.eventually (eventually_ge_atTop (2*b))]
    with n hg hl hh
  have hp := hg.pos
  have ht : Real.log (Real.exp 1/a n) ≤ 2 * Real.log (1/a n) := by
    have h1 := hg.large.trans (show depth n (a n) ≤ Real.log (1/a n) from min_le_right _ _)
    rw [Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp,one_div,Real.log_inv]
    rw [one_div,Real.log_inv] at h1
    linarith
  dsimp only [order] at *
  rw [min_eq_right hl]
  linarith only [hh,mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.sqrt n * a n by positivity)]

end Diagonal.Transition.CapOrder
