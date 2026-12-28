-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearExcess
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! The other side of the one-sided error (§7).
The tail is unnormalized, so we can use Tonelli/Fubini before dividing by M. -/

def tail (f p : Density n) (s : ℝ) :=
  mass ({x | s * p x < f x}.indicator p)
def inactive (f p : Density n) := mass ({x | f x ≤ p x}.indicator (cube n))

variable {f p : Density n} {t : ℝ} {v : V n} {δ : ℝ}

lemma inactive_omit (hf : IsLaw f) (hm : Measurable p) :
    omission f p 1 ≤ inactive f p := by
  apply integral_mono ((cube_isLaw n).integrable.indicator
    (level_meas hf.upper.measurable hm 1).compl)
    ((cube_isLaw n).integrable.indicator (measurableSet_le hf.upper.measurable hm))
  intro x
  by_cases hx : f x ≤ p x
  · simpa only [indicator_of_mem (show x ∈ {z | f z ≤ p z} from hx)] using
      (indicator_le_self' (s := {z | 1 * p z ≤ f z}ᶜ)
        (fun y _ => (cube_isLaw n).nonneg y) x)
  · simp [hx, le_of_not_ge hx]

lemma layer_above {x : V n} (hp : 0 ≤ p x) (h0 : p x = 0 → f x = 0) :
    (∫ s in Ioi (1:ℝ), {z | s * p z < f z}.indicator p x) = excess f p x := by
  rcases hp.eq_or_lt with h|h
  · simp [indicator, ← h, excess, h0 h.symm]
  have he : (fun s : ℝ => {z | s * p z < f z}.indicator p x) =
      (Iio (f x / p x)).indicator (fun _ => p x) := by
    ext s
    simp [indicator, lt_div_iff₀ h]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
    max_mul_of_nonneg _ _ h.le, sub_mul, div_mul_cancel₀ _ h.ne', one_mul, zero_mul]
  rfl

lemma above_integral (hf : IsLaw f) (ho : OnCube f) (t : ℝ) (v : V n) :
    IntegrableOn (tail f (tilt t v)) (Ioi 1) ∧
    (∫ s in Ioi (1:ℝ), tail f (tilt t v) s) = mass (excess f (tilt t v)) := by
  let p := tilt t v
  have hp : 0 ≤ p := tilt_nonneg t v
  have hm : Measurable p := tilt_meas t v
  let g := fun (s : ℝ) (x : V n) => {z | s * p z < f z}.indicator p x
  have h0 (x : V n) : p x = 0 → f x = 0 := by
    intro hx
    by_cases h : x ∈ Q n
    · exact False.elim ((kernel_pos t v x).ne' ((tilt_box t v h).symm.trans hx))
    · exact ho x h
  have he (x : V n) : (∫ s in Ioi (1:ℝ), g s x) = excess f p x :=
    layer_above (hp x) (h0 x)
  have hmeas : Measurable (Function.uncurry g) := by
    have h := (hm.comp (measurable_snd (α := ℝ))).indicator
      (measurableSet_lt (measurable_fst.mul (hm.comp measurable_snd))
        (hf.upper.measurable.comp measurable_snd))
    exact h
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioi (1:ℝ))).prod volume) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards with x
      change IntegrableOn (fun s => g s x) (Ioi (1:ℝ))
      by_cases hx : excess f p x = 0
      · have h : f x ≤ p x := by
          have := le_max_left (f x - p x) 0
          unfold excess at hx
          linarith
        apply (integrable_zero _ _ _).congr
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
        have h' : ¬ s * p x < f x := not_lt.mpr (h.trans (le_mul_of_one_le_left (hp x) hs.le))
        simp [g, h']
      · exact Integrable.of_integral_ne_zero ((he x).trans_ne hx)
    · have hh (x : V n) (s : ℝ) : ‖Function.uncurry g (s,x)‖ = g s x := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · rfl
        · exact indicator_nonneg (s := {z | s * p z < f z}) (fun y _ => hp y) x
      simp_rw [hh, he]
      exact excess_int hf.integrable (rel_int (factor_cont t v))
  exact ⟨hi.integral_prod_left, (integral_integral_swap hi).trans (by simp_rw [he]; rfl)⟩


lemma tail_meas (hf : IsLaw f) (hm : Measurable p) (s : ℝ) :
    MeasurableSet {x | s * p x < f x} :=
  measurableSet_lt (hm.const_mul _) hf.upper.measurable

lemma tail_nonneg (hp : 0 ≤ p) (f : Density n) (s : ℝ) : 0 ≤ tail f p s :=
  integral_nonneg (indicator_nonneg (fun x _ => hp x))

lemma tail_le (hf : IsLaw f) (hp : 0 ≤ p) (hm : Measurable p) (hi : Integrable p)
    (s : ℝ) : tail f p s ≤ mass p :=
  integral_mono (hi.indicator (tail_meas hf hm s)) hi (indicator_le_self' fun x _ => hp x)

lemma tail_anti (hf : IsLaw f) (hp : 0 ≤ p) (hm : Measurable p) (hi : Integrable p) :
    Antitone (tail f p) := by
  intro a b hab
  apply integral_mono (hi.indicator (tail_meas hf hm b)) (hi.indicator (tail_meas hf hm a))
  intro x
  by_cases h : b * p x < f x
  · simp [h, (mul_le_mul_of_nonneg_right hab (hp x)).trans_lt h]
  · simp [h, indicator]; split <;> first | exact hp x | exact le_rfl

lemma tail_gap (hf : IsLaw f) (hm : Measurable p) (hi : Integrable p)
    (ha : inactive f p = δ) (hd : L1 (fun x => p x - cube n x) ≤ δ / 2)
    (hu : mass p ≤ 2) (hδ : 0 ≤ δ) : tail f p 1 ≤ (1 - δ/4) * mass p := by
  let A := {x | f x ≤ p x}
  have hA : MeasurableSet A := measurableSet_le hf.upper.measurable hm
  have h1 : tail f p 1 + mass (A.indicator p) = mass p := by
    unfold tail mass
    rw [← integral_add (hi.indicator (tail_meas hf hm 1)) (hi.indicator hA)]
    congr 1
    ext x
    by_cases h : f x ≤ p x <;> simp [A, h, indicator]
  have h2 : mass (A.indicator (cube n)) - mass (A.indicator p) ≤ δ/2 := by
    apply le_trans _ hd
    unfold mass L1
    have hc := (cube_isLaw n).integrable
    rw [← integral_sub (hc.indicator hA) (hi.indicator hA)]
    apply integral_mono ((hc.indicator hA).sub' (hi.indicator hA)) (hi.sub' hc).abs
    intro x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      rw [abs_sub_comm]; exact le_abs_self _
    · simp [hx]
  change mass (A.indicator (cube n)) = _ at ha
  linarith [mul_le_mul_of_nonneg_left hu hδ]



/-- Prékopa input. Here the log threshold is measured relative to P,
so the point of contact is zero. -/
def Prekopa : Prop :=
  ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f → ∀ (t : ℝ) (v : V n),
  ConcaveOn ℝ {y | 0 < tail f (tilt t v) (Real.exp y)}
    (fun y => Real.log (tail f (tilt t v) (Real.exp y)))

lemma support_tail {S : ℝ → ℝ} (hm : Antitone S)
    (hc : ConcaveOn ℝ {y | 0 < S y} (fun y => Real.log (S y)))
    (hpos : ∃ y, 0 < y ∧ 0 < S y) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ y, S y ≤ S 0 * Real.exp (-k * y) := by
  obtain ⟨b, hb, hb'⟩ := hpos
  have h0 := hb'.trans_le (hm hb.le)
  let slope := fun x => (Real.log (S 0) - Real.log (S x)) / x
  let A := insert (0:ℝ) (slope '' Iio 0)
  have hA : A.Nonempty := ⟨0, mem_insert _ _⟩
  have hbound (y : ℝ) (hy : 0 < y) (hy' : 0 < S y) :
      slope y ∈ upperBounds A := by
    intro z hz
    rcases hz with rfl|⟨x, hx, rfl⟩
    · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hy' (hm hy.le))) hy.le
    change x < 0 at hx
    have hx' := h0.trans_le (hm hx.le)
    have hxy : 0 < y-x := by linarith
    have he : y / (y-x) + (-x) / (y-x) = 1 := by rw [← add_div, ← sub_eq_add_neg, div_self hxy.ne']
    have h := hc.2 hx' hy' (div_nonneg hy.le hxy.le)
      (div_nonneg (neg_nonneg.mpr hx.le) hxy.le) he
    have he' : y / (y-x) * x + -x / (y-x) * y = 0 := by field_simp; ring
    simp only [smul_eq_mul, he'] at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hxy] at h
    unfold slope
    rw [div_le_iff_of_neg hx, div_mul_eq_mul_div, div_le_iff₀ hy]
    linarith
  have hB : BddAbove A := ⟨_, hbound b hb hb'⟩
  refine ⟨sSup A, le_csSup hB (mem_insert _ _), ?_⟩
  intro y
  by_cases hy' : 0 < S y
  · rw [← Real.log_le_log_iff hy' (mul_pos h0 (Real.exp_pos _)),
      Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp]
    rcases lt_trichotomy y 0 with hy|rfl|hy
    · have h : slope y ≤ sSup A :=
        le_csSup hB (Or.inr (mem_image_of_mem slope (show y ∈ Iio 0 from hy)))
      unfold slope at h
      rw [div_le_iff_of_neg hy] at h
      linarith
    · simp
    · have h := csSup_le hA (hbound y hy hy')
      unfold slope at h
      rw [le_div_iff₀ hy] at h
      linarith
  · exact (le_of_not_gt hy').trans (mul_pos h0 (Real.exp_pos _)).le



lemma tangent_tilt (hpr : Prekopa) (hf : IsLaw f) (ho : OnCube f)
    (hw : 0 < mass (excess f (tilt t v))) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ y, tail f (tilt t v) (Real.exp y) ≤
      tail f (tilt t v) 1 * Real.exp (-k * y) := by
  have hm := tail_anti hf (tilt_nonneg t v) (tilt_meas t v) (rel_int (factor_cont t v))
  have hpos : ∃ y, 0 < y ∧ 0 < tail f (tilt t v) (Real.exp y) := by
    by_contra! h
    have hi := above_integral hf ho t v
    rw [← hi.2] at hw
    refine hw.not_ge (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hh := h (Real.log s) (Real.log_pos hs)
    rwa [Real.exp_log (lt_trans zero_lt_one hs)] at hh
  simpa using support_tail (S := fun y => tail f (tilt t v) (Real.exp y))
    (fun _ _ h => hm (Real.exp_le_exp.mpr h)) (hpr hf ho t v) hpos

lemma upper_integrate (hf : IsLaw f) (ho : OnCube f) (hp : Good (tilt t v))
    {k : ℝ}
    (h : ∀ y, tail f (tilt t v) (Real.exp y) ≤
      tail f (tilt t v) 1 * Real.exp (-k * y)) :
    max k 2 * mass (excess f (tilt t v)) ≤ 4 * mass (tilt t v) := by
  have hn := tilt_nonneg t v
  rcases le_total k 2 with hsmall|hlarge
  · have hw : mass (excess f (tilt t v)) ≤ 1 := by
      apply (integral_mono (excess_int hf.integrable hp.int) hf.integrable ?_).trans hf.mass.le
      intro x
      exact max_le (sub_le_self _ (hn x)) (hf.nonneg x)
    rw [max_eq_right hsmall]
    linarith [hp.lower]
  obtain ⟨hi, he⟩ := above_integral hf ho t v
  have hk' : -k < -1 := by linarith
  have hj := integrableOn_Ioi_rpow_of_lt hk' zero_lt_one
  have ht : mass (excess f (tilt t v)) ≤ mass (tilt t v) / (k-1) := by
    rw [← he]
    apply (integral_mono_ae hi (hj.integrable.const_mul (mass (tilt t v))) ?_).trans
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt hk' zero_lt_one, Real.one_rpow]
      apply le_of_eq
      rw [show -k + 1 = -(k-1) by ring, neg_div_neg_eq]
      ring
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      have hx' := lt_trans zero_lt_one hx
      have hv := h (Real.log x)
      rw [Real.exp_log hx', mul_comm (-k), ← Real.rpow_def_of_pos hx'] at hv
      exact hv.trans (mul_le_mul_of_nonneg_right
        (tail_le hf hn (tilt_meas t v) hp.int 1) (Real.rpow_pos_of_pos hx' _).le)
  rw [le_div_iff₀ (by linarith : 0 < k - 1)] at ht
  rw [max_eq_left hlarge]
  have hw : 0 ≤ mass (excess f (tilt t v)) := integral_nonneg fun x => le_max_right _ _
  linarith [mul_le_mul_of_nonneg_right hlarge hw, hp.pos]



lemma lower_point (hf : IsLaw f) (hm : Measurable p) (hp : Integrable p)
    {s : ℝ} :
    (1-s) * (mass p - tail f p s) ≤ mass (excess p f) := by
  have hi := hp.indicator (tail_meas hf hm s)
  unfold tail mass
  rw [← integral_sub hp hi, ← integral_const_mul]
  apply integral_mono ((hp.sub' hi).const_mul _) (excess_int hp hf.integrable)
  intro x
  by_cases hx : s * p x < f x
  · simp [hx, excess]
  · simp only [indicator, mem_ofPred_eq, hx, ↓reduceIte, sub_zero]
    exact le_max_of_le_left (by linarith [le_of_not_gt hx] : (1-s) * p x ≤ p x - f x)

lemma lower_integrate (hf : IsLaw f) (hm : Measurable p) (hp : Good p)
    {k c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h0 : tail f p 1 ≤ (1-c) * mass p)
    (h : ∀ y, tail f p (Real.exp y) ≤ tail f p 1 * Real.exp (-k * y)) :
    c^2 * mass p ≤ 8 * max k 2 * mass (excess p f) := by
  let R := max k 2
  let z := c / (2 * R)
  have hr : 2 ≤ R := le_max_right _ _
  have hr' : 0 < R := by linarith
  have hz : 0 < z := by unfold z; positivity
  have he : z * (2 * R) = c := div_mul_cancel₀ _ (by positivity)
  have hz' : z ≤ 1 := by nlinarith
  have h1 : z / 2 ≤ 1 - Real.exp (-z) := by
    have hh : 1 ≤ (1-z/2) * Real.exp z := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp z)
        (by linarith : 0 ≤ 1-z/2)]
    rw [Real.exp_neg]
    linarith [(inv_le_iff_one_le_mul₀ (Real.exp_pos z)).mpr hh]
  have h2 : tail f p (Real.exp (-z)) ≤ (1-c/2) * mass p := by
    apply (h (-z)).trans
    rw [neg_mul_neg, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    have he' : 1-c/2 ≤ Real.exp (-(k*z)) := by
      linarith [Real.add_one_le_exp (-(k*z)), mul_le_mul_of_nonneg_right
        (show k ≤ R from le_max_left _ _) hz.le]
    have hmp : 0 ≤ (1-c/2) * mass p := mul_nonneg (by linarith) hp.pos.le
    apply h0.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left he' hmp)
    linarith [mul_nonneg (sq_nonneg c) hp.pos.le]
  have hh := lower_point (s := Real.exp (-z)) hf hm hp.int
  have h3 : (z/2) * (c/2 * mass p) ≤ mass (excess p f) :=
    (mul_le_mul h1 (by linarith) (by have := hp.pos; positivity) (by linarith)).trans hh
  change c^2 * mass p ≤ 8 * R * _
  linarith [mul_le_mul_of_nonneg_left h3 hr'.le, congrArg (fun a => a * c * mass p) he]



def tailC (δ : ℝ) := 32 / (δ/4)^2

lemma positive_error (hpr : Prekopa) (hf : IsLaw f) (ho : OnCube f)
    (hp : Good (tilt t v)) (hw : 0 < mass (excess f (tilt t v)))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : inactive f (tilt t v) = δ)
    (hd : deviation (factor t v) ≤ (δ / 2)^2) :
    mass (excess f (tilt t v)) ≤ tailC δ * mass (excess (tilt t v) f) := by
  have hdist : L1 (fun x => tilt t v x - cube n x) ≤ δ / 2 := by
    have hi := rel_close (rel_int (factor_cont t v))
      (rel_int (((factor_cont t v).sub (continuous_const (y := (1:ℝ)))).pow 2))
    exact le_of_sq_le_sq (hi.trans hd) (by positivity)
  obtain ⟨k, _, ht⟩ := tangent_tilt hpr hf ho hw
  have hu := upper_integrate hf ho hp ht
  have hl := lower_integrate hf (tilt_meas t v) hp (by positivity : 0 < δ/4)
    (by linarith) (tail_gap hf (tilt_meas t v) hp.int ha hdist hp.upper hδ.le) ht
  have hr : 0 < max k 2 := by have := le_max_right k 2; linarith
  unfold tailC
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (δ/4)^2)]
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (δ / 4))]


end Linear
end Diagonal
