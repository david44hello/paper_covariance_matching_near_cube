-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsFlat
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

open CompactTests.FromPaths

/-- An explicit accuracy at which projection domination puts each
normalized scalar slice inside the quantitative window of §5. -/
def precision : ℝ := 1/10^20
def threshold : ℝ := (precision/16)^2 / 400000000

theorem prec_pos : 0 < precision := by norm_num [precision]
theorem prec_small : precision ≤ 1/256 := by norm_num [precision]
theorem thresh_pos : 0 < threshold := by have := prec_pos; unfold threshold; positivity

theorem center_bounds {g : ℝ → ℝ} (E : Expansion g A d)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/256) (hd : A*d ≤ (s/16)^2)
    {x : ℝ} (hx : |x| ≤ 15/16) : |2*g x - 1| ≤ s := by
  have hx' : |x| < 1 := by linarith
  have he := (abs_le.mp (E.exp_close hs (by linarith) hd hx')).2
  have h1 : 2*g x ≤ Real.exp (E.h + E.slope*x) := by
    rw [E.formula _ hx']
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (sub_le_self _ (E.bounds _ hx').1)
  have hl : |x| < 1-4*A/s*d := by
    rw [div_mul_eq_mul_div]
    have h2 : 4*A*d/s < 1/16 := (div_lt_iff₀ hs).mpr (by nlinarith)
    linarith
  have h2 := E.core hs (by linarith) hd hl
  rw [abs_le]
  constructor <;> linarith

theorem marginal_bounds (hf : IsLaw f) (ho : OnCube f) (hb : 4 ≤ B)
    (hz : z B f ≤ threshold) (i : Fin (n+1)) {x : ℝ} (hx : |x| ≤ 15/16) :
    |shift f i x| ≤ precision := by
  have hu := (zi_bounds OneDim.scalar one_pos hb hf ho i).2.trans hz
  obtain ⟨_,hs⟩ := OneDim.marginal_support hb hf ho i
    (hu.trans (by norm_num [threshold,precision]))
  exact center_bounds hs.expansion.some prec_pos prec_small
    ((le_div_iff₀' (by norm_num : (0:ℝ)<400000000)).mp hu) hx

theorem scalar_dom (hf : IsLaw f) (ho : OnCube f) (hd : Dom2 f (1+4*precision))
    (i : Fin (n+1)) :
    (∀ x, |x| ≤ 15/16 → |2*marginal f i x - 1| ≤ 1/256) ∧
    (∀ x, marginal f i x ≤ 33/64) := by
  have hc := cov_dom hf ho hd i i
  rw [cube_cov,Matrix.diagonal_apply_eq] at hc
  have hz : zi 4 f i ≤ 128 * precision := by
    unfold zi
    have h := OneDim.scalar f hf ho i
    linarith only [h,(abs_le.mp hc).1,prec_pos]
  obtain ⟨_,hs⟩ := OneDim.marginal_support (B := 4) le_rfl hf ho i
    (hz.trans (by norm_num [precision]))
  have hu : 400000000 * zi 4 f i ≤ ((1/256)/16)^2 :=
    (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 400000000)).trans
      (by norm_num [precision])
  have hm (x) (hx : |x| ≤ 15/16) :=
    center_bounds hs.expansion.some (by norm_num : (0:ℝ)<1/256) le_rfl hu hx
  refine ⟨hm,?_⟩
  intro x
  by_contra! hx
  let p := marginal f i
  have h1 : 33/64 < p x := hx
  have h2 : 0 < p x := by linarith
  have hh := support_marg ho h2
  have h3 := hm 0 (by norm_num)
  have h4 := hm (x/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  change |2*p 0-1| ≤ 1/256 at h3
  change |2*p (x/2)-1| ≤ 1/256 at h4
  rw [abs_le] at h3 h4
  have h0 : 0 < p 0 := by linarith
  have h5 : 0 < p (x/2) := by linarith
  have h6 := (OneDim.marginal_law_cube hf ho i).lc.2 h2 h0
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,mul_zero,add_zero,one_div,inv_mul_eq_div] at h6
  have h7 : p x * p 0 ≤ p (x/2)^2 := by
    rw [← Real.log_le_log_iff (mul_pos h2 h0) (pow_pos h5 2),
      Real.log_mul h2.ne' h0.ne',Real.log_pow]
    unfold p
    norm_num
    linarith only [h6]
  nlinarith only [h7,mul_le_mul h1.le (show 127/256 ≤ p 0 by linarith)
    (by norm_num) h2.le,pow_le_pow_left₀ h5.le (show p (x/2) ≤ 129/256 by linarith) 2]

variable {F : Density (n+2)} {i : Fin (n+2)} {j : Fin (n+1)}

theorem slice_dom (hf : IsLaw F) (ho : OnCube F) (hb : 4 ≤ B) (hz : z B F ≤ threshold)
    (hd : ∀ᵐ t, |t| ≤ 1 → Dom2 (sectionAt F i t) ((1+precision)/2))
    {x : ℝ} (hx : |x| < 15/16) :
    0 < marginal F i x ∧
    (∀ y, |y| ≤ 15/16 → 1/5 ≤ pair F i j x y ∧ pair F i j x y ≤ 1/3) ∧
    (∀ y, pair F i j x y ≤ marginal F i x * (33/64)) ∧
    ∀ y, |y| ≤ 13/16 → marginal F i x * (1/4) ≤ pair F i j x y := by
  have hp (z : ℝ) (h : |z| < 15/16) : 0 < marginal F i z := by
    have he := (abs_le.mp (marginal_bounds hf ho hb hz i h.le)).1
    unfold shift at he
    linarith only [he,prec_small]
  have hm := hp x hx
  have h0 := marginal_bounds hf ho hb hz i hx.le
  have hint : x ∈ interior {t | 0 < marginal F i t} :=
    interior_maximal (show {t : ℝ | |t| < 15/16} ⊆ {t | 0 < marginal F i t} from fun t ht => hp t ht)
      (isOpen_lt continuous_abs continuous_const) hx
  have hu := Lifting.interior_dom hf ho hint (by linarith) hd
  obtain ⟨hl,hc⟩ := cond_law hf ho i x hm
  obtain ⟨h1,h2⟩ := scalar_dom hl hc (dom_cond prec_pos (by linarith [prec_small]) hm h0 hu) j
  refine ⟨hm,?_,?_,?_⟩
  · intro y hy
    rw [← fact hm]
    have he := abs_le.mp (h1 y hy)
    rw [shift,abs_le] at h0
    have hv : 49/100 ≤ marginal F i x ∧ marginal F i x ≤ 51/100 := by
      constructor <;> linarith [prec_small]
    have hw : 49/100 ≤ marginal (Affinity.cond F i x) j y ∧
        marginal (Affinity.cond F i x) j y ≤ 51/100 := by constructor <;> linarith
    exact ⟨le_trans (by norm_num : (1:ℝ)/5 ≤ 49/100*(49/100))
      (mul_le_mul hv.1 hw.1 (by norm_num) hm.le),
      (mul_le_mul hv.2 hw.2 (marginal_nonneg hl _ _) (by norm_num)).trans (by norm_num)⟩
  · intro y
    rw [← fact hm]
    exact mul_le_mul_of_nonneg_left (h2 _) hm.le
  intro y hy
  rw [← fact hm]
  have he := (abs_le.mp (h1 y (by linarith))).1
  exact mul_le_mul_of_nonneg_left (by linarith) hm.le

end Diagonal.CompactFits

