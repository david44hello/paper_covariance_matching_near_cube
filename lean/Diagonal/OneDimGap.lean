-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.OneDimCompare
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.OneDim

open Real
variable {p : ℝ → ℝ} {d t : ℝ}

/-- Proximity to the equal-mean tilt, with d an upper bound for the
corrected deficit. -/
structure Near (p : ℝ → ℝ) (d t : ℝ) : Prop extends Law p where
  small : d ≤ 1 / 10^16
  matched : (∫ x, x * p x) = ∫ x, x * tilt t x
  budget : 1 - 3 * (∫ x, x^2 * p x) + 4 * (∫ x, x * p x)^2 ≤ d

namespace Near

lemma mean_sq (h : Near p d t) : (∫ x, x * p x)^2 ≤ d := by
  linarith only [h.budget,h.toLaw.variance,sq_nonneg (∫ x, x * p x)]

lemma nonneg (h : Near p d t) : 0 ≤ d := (sq_nonneg _).trans h.mean_sq

lemma tilt_sq (h : Near p d t) : t^2 ≤ 16*d := by
  have hr : 1/2 ≤ 1 - (∫ x, x^2 * tilt t x) := by
    have hm := h.mean_sq
    rw [h.matched] at hm
    linarith only [tilt_variance t, hm, h.small]
  have he : t * (1 - (∫ x, x^2 * tilt t x)) = 2 * (∫ x, x * p x) := by
    rw [h.matched, tilt_second, tilt_mean]
    have hp := M_pos t
    field_simp
    linarith only [(endpoint t).2.2]
  have hl : |t| ≤ 4 * |∫ x, x * p x| := by
    apply_fun abs at he
    rw [abs_mul,abs_of_pos (show 0 < 1 - (∫ x, x^2 * tilt t x) by linarith only [hr]),
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    linarith only [he, mul_le_mul_of_nonneg_left hr (abs_nonneg t)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  linarith only [hsq,h.mean_sq]

lemma tilt_small (h : Near p d t) : |t| ≤ 1/8 := by
  nlinarith only [sq_abs t,h.tilt_sq,h.small]

lemma gap (h : Near p d t) : ∃ a b : ℝ,
    Integrable (fun x => |(x-a)*(x-b)*(tilt t x - p x)|) ∧
    (∫ x, |(x-a)*(x-b)*(tilt t x - p x)|) ≤ d := by
  obtain ⟨a,b,hc⟩ := h.toLaw.crossing t
  obtain ⟨h₁,e₁⟩ := Scalar.integral_monicQuadratic_mul a b h.int h.second_int
  obtain ⟨h₂,e₂⟩ := Scalar.integral_monicQuadratic_mul a b (tilt_int t) (tilt_second_int t)
  have he : (fun x => |(x-a)*(x-b)*(tilt t x - p x)|) =ᵐ[volume]
      fun x => (x-a)*(x-b)*tilt t x - (x-a)*(x-b)*p x := by
    filter_upwards [hc.inside, hc.outside] with x hi ho
    rw [← mul_sub]
    apply abs_of_nonneg
    by_cases hx : x ∈ Icc a b
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2))
        (sub_nonpos.mpr (sub_nonneg.mp (hi hx)))
    apply mul_nonneg _ (sub_nonneg.mpr (sub_nonpos.mp (ho hx)))
    rcases lt_or_ge x a with hx'|hx'
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx'.le)
        (sub_nonpos.mpr (hx'.le.trans hc.le))
    exact mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr (le_of_not_ge fun hx'' => hx ⟨hx',hx''⟩))
  refine ⟨a,b,(h₂.sub h₁).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_sub h₂ h₁,e₂,e₁,h.mass,tilt_mass,← h.matched]
  have hv := tilt_variance t
  rw [← h.matched] at hv
  linarith only [hv,h.budget,h.nonneg,sq_nonneg (∫ x, x * p x)]

end Near

lemma exists_low {g : ℝ → ℝ} (hi : Integrable g) (hn : ∀ x, 0 ≤ g x)
    (hg : (∫ x, g x) ≤ d) (z : ℝ) :
    ∃ x ∈ Icc (z-1/64) (z+1/64), g x ≤ 32*d := by
  let J := Icc (z-1/64) (z+1/64)
  have hm : volume.real J = 1/32 := by
    unfold J
    rw [Measure.real,volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have hj : MeasurableSet J := measurableSet_Icc
  have hc : IntegrableOn (fun _ => 32*d) J :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hb : (∫ x in J, g x) ≤ d :=
    (setIntegral_le_integral hi (Eventually.of_forall hn)).trans hg
  by_contra! hh
  have hpos : 0 < ∫ x in J, g x - 32*d := by
    apply (integral_pos_iff_support_of_nonneg_ae _
      (hi.integrableOn.sub hc)).mpr
    · apply lt_of_lt_of_le _ (measure_mono (show J ⊆ Function.support
          ((fun x => g x) - (fun _ => 32*d)) from fun x hx => (sub_pos.mpr (hh x hx)).ne'))
      rw [Measure.restrict_apply hj, inter_self]
      unfold J
      rw [volume_Icc, ENNReal.ofReal_pos]
      linarith
    filter_upwards [ae_restrict_mem hj] with x hx
    exact sub_nonneg.mpr (hh x hx).le
  rw [integral_sub hi.integrableOn hc, setIntegral_const, hm,smul_eq_mul] at hpos
  linarith


lemma separated (a b c : ℝ) :
    ∃ z : ℝ, |z-c| ≤ 1/12 ∧ 1/32 ≤ |z-a| ∧ 1/32 ≤ |z-b| := by
  by_contra! h
  have bad (z : ℝ) (hz : |z-c| ≤ 1/12) : |z-a| < 1/32 ∨ |z-b| < 1/32 :=
    or_iff_not_imp_left.mpr fun ha => h z hz (le_of_not_gt ha)
  have h₁ := bad (c-1/12) (by rw [abs_le]; constructor <;> linarith)
  have h₂ := bad c (by norm_num)
  have h₃ := bad (c+1/12) (by rw [abs_le]; constructor <;> linarith)
  simp only [abs_lt] at h₁ h₂ h₃
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;> linarith

lemma Near.witness (h : Near p d t) (c : ℝ) :
    ∃ x : ℝ, |x-c| ≤ 1/8 ∧ |tilt t x - p x| ≤ 131072*d := by
  obtain ⟨a,b,hi,hh⟩ := h.gap
  obtain ⟨z,hz,ha,hb⟩ := separated a b c
  obtain ⟨x,hx,hg⟩ := exists_low hi (fun _ => abs_nonneg _) hh z
  have hd (v : ℝ) (hv : 1/32 ≤ |z-v|) : 1/64 ≤ |x-v| := by
    have ht : |z-x| ≤ 1/64 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith only [ht,hv,abs_sub_le z x v]
  refine ⟨x,abs_le.mpr ⟨by linarith [hx.1,(abs_le.mp hz).1],
    by linarith [hx.2,(abs_le.mp hz).2]⟩,?_⟩
  rw [abs_mul,abs_mul] at hg
  have ht := mul_le_mul (hd a ha) (hd b hb) (by norm_num : (0:ℝ) ≤ 1/64) (abs_nonneg _)
  linarith only [hg,mul_le_mul_of_nonneg_right ht (abs_nonneg (tilt t x - p x))]


lemma M_bounds (ht : |t| ≤ 1) : 2 ≤ M t ∧ M t ≤ 2+2*t^2 := by
  have H (c : ℝ) : IntegrableOn (fun x => t*x+c) I ∧
      (∫ x in I, t*x+c) = 2*c := by
    have hi : IntegrableOn (fun x : ℝ => x) I := continuous_id.integrableOn_Icc
    have hc : IntegrableOn (fun _ : ℝ => c) I := integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine ⟨(hi.const_mul t).add hc,?_⟩
    rw [integral_add (hi.const_mul t) hc, integral_const_mul, I, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_id, setIntegral_const]
    norm_num [Measure.real,volume_Icc]
  constructor
  · have h := setIntegral_mono_on (H 1).1 (int_exp t) measurableSet_Icc
      (fun x _ => add_one_le_exp (t*x))
    rw [(H 1).2] at h
    unfold M
    linarith
  have h := setIntegral_mono_on (int_exp t) (H (1+t^2)).1 measurableSet_Icc (by
    intro x hx
    have h₁ : |t*x| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs, sq_abs] at h₂
    linarith only [h₂,(abs_le.mp (abs_exp_sub_one_sub_id_le (h₁.trans ht))).2])
  rw [(H (1+t^2)).2] at h
  unfold M
  linarith

lemma log_diff {u v e : ℝ} (hu : 1/8 ≤ u) (hv : 1/8 ≤ v) (he : |u-v| ≤ e) :
    |log u - log v| ≤ 8*e := by
  have h (a b : ℝ) (ha : 1/8 ≤ a) (hb : 1/8 ≤ b) (hd : a-b ≤ e) :
      log a - log b ≤ 8*e := by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← log_div ha'.ne' hb'.ne']
    apply (log_le_sub_one_of_pos (div_pos ha' hb')).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hb']
    linarith only [hd, mul_le_mul_of_nonneg_left hb ((abs_nonneg _).trans he)]
  exact abs_le.mpr ⟨by linarith only [h v u hv hu (by linarith [(abs_le.mp he).1])],
    h u v hu hv (abs_le.mp he).2⟩

def q (p : ℝ → ℝ) (t x : ℝ) : ℝ := log 2 + log (p x) - t*x

lemma Near.log_witness (h : Near p d t) (c : ℝ) (hc : |c| ≤ 3/4) :
    ∃ x : ℝ, |x-c| ≤ 1/8 ∧ 0 < p x ∧ |q p t x| ≤ 2000000*d := by
  obtain ⟨x,hx,hv⟩ := h.witness c
  have hi : x ∈ I := by
    rw [abs_le] at hx hc
    constructor <;> linarith
  obtain ⟨hm,hm'⟩ := M_bounds (show |t| ≤ 1 by linarith only [h.tilt_small])
  have hl : 1/4 ≤ tilt t x := by
    rw [tilt_on t hi, le_div_iff₀ (M_pos t)]
    have ht : |t*x| ≤ 1/8 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hi)).trans h.tilt_small
    linarith only [h.tilt_sq,h.small,hm', (abs_le.mp ht).1, add_one_le_exp (t*x)]
  have hp : 1/8 ≤ p x := by linarith only [hl,(abs_le.mp hv).2,h.small]
  have he := log_diff (by linarith only [hl] : 1/8 ≤ tilt t x) hp hv
  rw [tilt_on t hi,log_div (exp_pos _).ne' (M_pos t).ne',log_exp] at he
  have hm'' := log_diff (show 1/8 ≤ M t by linarith) (by norm_num : (1:ℝ)/8 ≤ 2)
    (show |M t - 2| ≤ 32*d by rw [abs_le]; constructor <;> linarith [h.tilt_sq,h.nonneg])
  refine ⟨x,hx,by linarith,?_⟩
  rw [q,abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hm'',h.nonneg]

end Diagonal.OneDim
