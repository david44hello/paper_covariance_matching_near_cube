-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimGap
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real

section Concave
variable {S : Set ℝ} {g : ℝ → ℝ} {x y z : ℝ}

lemma secant (hg : ConcaveOn ℝ S g) (hx : x ∈ S) (hz : z ∈ S)
    (hxy : x < y) (hyz : y < z) :
    (g z - g y) / (z-y) ≤ (g y - g x) / (y-x) := by
  have hp : 0 < z-x := sub_pos.mpr (hxy.trans hyz)
  have hab : (z-y)/(z-x)+(y-x)/(z-x) = 1 := by
    rw [← add_div,show z-y+(y-x) = z-x by ring,div_self hp.ne']
  have h := hg.2 hx hz (div_nonneg (sub_nonneg.mpr hyz.le) hp.le)
    (div_nonneg (sub_nonneg.mpr hxy.le) hp.le) hab
  have he : (z-y)/(z-x)*x+(y-x)/(z-x)*z = y := by field_simp; ring
  simp only [smul_eq_mul, he] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hp] at h
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  linarith only [h]

lemma supporting (hg : ConcaveOn ℝ S g) (hx : x ∈ S) (hz : z ∈ S)
    (h₁ : x < 0) (h₂ : 0 < z) :
    0 ∈ S ∧ ∃ r : ℝ, ∀ u ∈ S, g u ≤ g 0 + r*u := by
  have hm : 0 ∈ S := hg.1.ordConnected.out hx hz ⟨h₁.le,h₂.le⟩
  let A := (fun w => (g w-g 0)/(w-0)) '' (S ∩ Ioi 0)
  have ha : A.Nonempty := ⟨_,z,⟨hz,h₂⟩,rfl⟩
  have hb (v : ℝ) (hv : v ∈ S) (hv' : v < 0) :
      (g 0-g v)/(0-v) ∈ upperBounds A := by
    rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩
    exact secant hg hv hw hv' hw'
  have hbd : BddAbove A := ⟨_,hb x hx h₁⟩
  refine ⟨hm,sSup A,?_⟩
  intro u hu
  rcases lt_trichotomy u 0 with h|rfl|h
  · have hv := csSup_le ha (hb u hu h)
    rw [le_div_iff₀ (sub_pos.mpr h)] at hv
    linarith only [hv]
  · simp
  have hv : (g u-g 0)/(u-0) ≤ sSup A := le_csSup hbd ⟨u,⟨hu,h⟩,rfl⟩
  rw [div_le_iff₀ (sub_pos.mpr h)] at hv
  linarith only [hv]

lemma small_support (hg : ConcaveOn ℝ S g) (hx : x ∈ S) (hz : z ∈ S)
    (h₁ : x ≤ -1/2) (h₂ : x+1/4 ≤ y) (h₃ : y < 0) (h₄ : 1/2 ≤ z)
    (h₅ : -1 ≤ y) {e : ℝ} (he : 0 ≤ e)
    (hX : |g x| ≤ e) (hY : |g y| ≤ e) (hZ : |g z| ≤ e) :
    0 ∈ S ∧ |g 0| ≤ 9*e ∧ ∃ r : ℝ, |r| ≤ 20*e ∧ ∀ u ∈ S, g u ≤ g 0 + r*u := by
  obtain ⟨h0,r,hr⟩ := supporting hg hx hz (by linarith) (by linarith)
  rw [abs_le] at hX hY hZ
  have hb : (g 0-g y)/(0-y) ≤ 8*e := by
    have hxy : x < y := by linarith
    apply (secant hg hx h0 hxy h₃).trans
    rw [div_le_iff₀ (sub_pos.mpr hxy)]
    linarith only [hX,hY,mul_le_mul_of_nonneg_left h₂ he]
  rw [div_le_iff₀ (sub_pos.mpr h₃)] at hb
  have hu : g 0 ≤ 9*e := by linarith only [hb,hY,mul_le_mul_of_nonneg_left h₅ he]
  have hl : -e ≤ g 0 := by
    rcases le_total r 0 with h|h
    · linarith only [hr z hz,hZ,mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ z)]
    linarith only [hr x hx,hX,mul_nonpos_of_nonneg_of_nonpos h (by linarith : x ≤ 0)]
  refine ⟨h0,abs_le.mpr ⟨by linarith,hu⟩,r,abs_le.mpr ⟨?_,?_⟩,hr⟩
  · by_cases h : r ≤ 0
    · linarith only [hr z hz,hZ,hu,mul_le_mul_of_nonpos_left h₄ h]
    linarith
  by_cases h : 0 ≤ r
  · linarith only [hr x hx,hX,hu,mul_le_mul_of_nonneg_left h₁ h]
  linarith

end Concave

variable {p : ℝ → ℝ} {d t s : ℝ}

lemma Law.concave_q (hp : Law p) (t : ℝ) :
    ConcaveOn ℝ {x | 0 < p x} (q p t) := by
  refine ⟨hp.lc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hp.lc.2 hx hy ha hb hab
  simp only [q,smul_eq_mul] at h ⊢
  linarith only [h,congrArg (fun u => u*log 2) hab]

/-- A supporting line to the logarithm of the relative density at zero. -/
structure Support (p : ℝ → ℝ) (d s : ℝ) : Prop extends Law p where
  nonneg : 0 ≤ d
  small : d ≤ 1 / 10^16
  zero : 0 < p 0
  height : |q p s 0| ≤ 18000000*d
  tilt_sq : s^2 ≤ 40*d
  top : ∀ x, 0 < p x → q p s x ≤ q p s 0

lemma Near.support (h : Near p d t) : ∃ s : ℝ, Support p d s := by
  obtain ⟨x,hx,hxp,hX⟩ := h.log_witness (-3/4) (by norm_num)
  obtain ⟨y,hy,_,hY⟩ := h.log_witness (-1/4) (by norm_num)
  obtain ⟨z,hz,hzp,hZ⟩ := h.log_witness (3/4) (by norm_num)
  rw [abs_le] at hx hy hz
  obtain ⟨h0,hq,r,hr,hs⟩ := small_support (h.toLaw.concave_q t) hxp hzp
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (show 0 ≤ 2000000*d by linarith [h.nonneg]) hX hY hZ
  refine ⟨t+r,h.toLaw,h.nonneg,h.small,h0,?_,?_,?_⟩
  · simp only [q,mul_zero,sub_zero] at hq ⊢
    linarith only [hq]
  · have h₁ : |r| ≤ 1/10000000 := by linarith only [hr,h.small]
    have h₂ : r^2 ≤ 4*d := by
      have hm := mul_le_mul h₁ hr (abs_nonneg _) (by norm_num)
      rw [← sq, sq_abs] at hm
      linarith only [hm]
    linarith only [sq_nonneg (t-r),h₂,h.tilt_sq]
  intro u hu
  have hu' := hs u hu
  unfold q at hu' ⊢
  linarith only [hu']

lemma Law.support (hp : Law p) (hd : d ≤ 1 / 10^16)
    (hb : 1 - 3 * (∫ x, x^2 * p x) + 4 * (∫ x, x * p x)^2 ≤ d) :
    ∃ s : ℝ, Support p d s := by
  obtain ⟨t,ht⟩ := hp.match_tilt
  exact Near.support (p := p) (d := d) (t := t) ⟨hp,hd,ht,hb⟩

def envelope (p : ℝ → ℝ) (s x : ℝ) := exp (q p s 0 + s*x)
def residual (p : ℝ → ℝ) (s x : ℝ) := 1 - 2*p x / envelope p s x

namespace Support

lemma slope (h : Support p d s) : |s| ≤ 1/4 := by
  nlinarith only [sq_abs s,h.tilt_sq,h.small]

lemma lower (h : Support p d s) (x : ℝ) (hx : x ∈ I) : 1/2 ≤ envelope p s x := by
  have h₁ : |s*x| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans h.slope
  unfold envelope
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h.height).1,h.small,add_one_le_exp (q p s 0 + s*x)]

lemma formula (p : ℝ → ℝ) (s x : ℝ) :
    2*p x = exp (q p s 0 + s*x) * (1-residual p s x) := by
  rw [residual,sub_sub_cancel,envelope,mul_div_cancel₀ _ (exp_pos _).ne']

lemma log_ratio (x : ℝ) (hx : 0 < p x) :
    log (2*p x / envelope p s x) = q p s x - q p s 0 := by
  rw [envelope,log_div (by positivity) (exp_pos _).ne', log_mul (by norm_num) hx.ne', log_exp]
  unfold q
  ring

lemma range_residual (h : Support p d s) (x : ℝ) :
    0 ≤ residual p s x ∧ residual p s x ≤ 1 := by
  have he : 0 < envelope p s x := exp_pos _
  unfold residual
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (div_nonneg (by linarith [h.nn x]) he.le)⟩
  rcases (h.nn x).eq_or_lt with hx|hx
  · simp [← hx]
  rw [← log_le_log_iff (div_pos (by positivity) he) one_pos,log_ratio x hx,log_one]
  exact sub_nonpos.mpr (h.top _ hx)

lemma monotone_residual (h : Support p d s) {x y : ℝ}
    (hx : x ∈ Icc 0 y ∨ x ∈ Icc y 0) : residual p s x ≤ residual p s y := by
  rcases (h.nn y).eq_or_lt with hy|hy
  · simpa [residual,← hy] using (h.range_residual x).2
  let A := {z | 0 < p z ∧ q p s y ≤ q p s z}
  have hc : Convex ℝ A := (h.toLaw.concave_q s).convex_ge _
  have h₁ : (0:ℝ) ∈ A := ⟨h.zero,h.top _ hy⟩
  have h₂ : y ∈ A := ⟨hy,le_rfl⟩
  have h₃ : x ∈ A := hx.elim (fun h => hc.ordConnected.out h₁ h₂ h)
    (fun h => hc.ordConnected.out h₂ h₁ h)
  have hxp : 0 < p x := h₃.1
  unfold residual
  apply sub_le_sub_left
  have hpos (z : ℝ) (hz : 0 < p z) : 0 < 2*p z / envelope p s z :=
    div_pos (by positivity) (exp_pos _)
  rw [← log_le_log_iff (hpos y hy) (hpos x hxp), log_ratio y hy, log_ratio x hxp]
  exact sub_le_sub h₃.2 le_rfl


lemma residual_zero (h : Support p d s) : residual p s 0 = 0 := by
  have he : 2 * p 0 / envelope p s 0 = 1 := by
    rw [← exp_log (div_pos (mul_pos (by norm_num) h.zero) (show 0 < envelope p s 0 from exp_pos _)),
      log_ratio 0 h.zero,sub_self,exp_zero]
  rw [residual,he,sub_self]

lemma residual_one_iff (x : ℝ) :
    residual p s x = 1 ↔ p x = 0 := by
  have he : 0 < envelope p s x := exp_pos _
  simp [residual,div_eq_zero_iff,he.ne']

/-- The potential has convex effective domain and is convex there. The
complement of the domain is given exactly by residual = 1. -/
lemma convex_potential (h : Support p d s) :
    ConvexOn ℝ {x | 0 < p x} (fun x => -log (1-residual p s x)) := by
  have hc := h.toLaw.concave_q s
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have he (z : ℝ) (hz : 0 < p z) : log (1-residual p s z) = q p s z - q p s 0 := by
    rw [residual,sub_sub_cancel, log_ratio z hz]
  simp only [he _ (hc.1 hx hy ha hb hab),he _ hx,he _ hy]
  have hq := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hq ⊢
  linarith only [hq,congrArg (fun u => u*q p s 0) hab]

end Support

lemma Law.levels (h : Law p) (σ : ℝ) (hσ : σ < 1) :
    Convex ℝ {x | |x| < 1 ∧ 1-σ ≤ 2*p x} := by
  have hp : 0 < (1-σ)/2 := by linarith
  have he : {x | |x| < 1 ∧ 1-σ ≤ 2*p x} =
      Ioo (-1) 1 ∩ {x | 0 < p x ∧ log ((1-σ)/2)+0*x ≤ log (p x)} := by
    ext x
    simp only [mem_ofPred_eq,abs_lt,mem_inter_iff,mem_Ioo,zero_mul,add_zero]
    apply and_congr_right
    intro _
    constructor
    · intro hx
      exact ⟨by linarith,log_le_log hp (by linarith)⟩
    rintro ⟨hx,hx'⟩
    linarith only [(log_le_log_iff hp hx).mp hx']
  rw [he]
  exact (convex_Ioo _ _).inter (h.level _ _)

end Diagonal.OneDim
