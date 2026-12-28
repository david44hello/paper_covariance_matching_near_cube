-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityPair
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

namespace Box
variable (P : Box n)

theorem move_le (x : V n) (hx : x ∈ Q n) (i : Fin n) :
    |P.T x i - x i| ≤ 2 * P.loss := by
  rw [T, show P.center i + (1-P.l i)*x i - x i = P.center i - P.l i*x i by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (P.l_nonneg i)]
  linarith [P.le i, P.l_le i, mul_le_of_le_one_right (P.l_nonneg i) (hx i)]

theorem compare {f W : Density n} (hf : IsLaw f) (hc : OnCube f)
    (hp : 0 < P.mass f) (hq : 1-P.loss ≤ P.mass f)
    (hw : Continuous W) (hb : ∀ x ∈ Q n, |W x| ≤ 1)
    (hm : ∀ x ∈ Q n, |W (P.T x) - W x| ≤ 4 * P.loss) :
    |(∫ x, W x * f x) - ∫ x, W x * P.inner f x| ≤ 6 * P.loss := by
  let g := P.inner f
  have hg : IsLaw g := P.inner_law hf hp
  have ho : OnCube g := P.inner_onCube f
  have hdom {u : Density n} (hu : IsLaw u) (hcu : OnCube u) :
      ∀ x, ‖W x * u x‖ ≤ u x := by
    intro x
    by_cases hx : x ∈ Q n
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.nonneg x)]
      exact mul_le_of_le_one_left (hu.nonneg _) (hb _ hx)
    simp [hcu _ hx]
  have hi : Integrable (fun x => W x * f x) :=
    hf.integrable.mono' (hw.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (Eventually.of_forall (hdom hf hc))
  have h1 : |∫ x in P.regionᶜ, W x * f x| ≤ P.loss := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) (le_trans
      (integral_mono hi.norm.integrableOn hf.integrable.integrableOn (hdom hf hc)) ?_)
    have h := integral_add_compl P.region_meas hf.integrable
    rw [hf.mass] at h
    unfold mass at hq
    linarith
  have hj : Integrable (fun x => W x * g x) :=
    hg.integrable.mono' (hw.aestronglyMeasurable.mul hg.integrable.aestronglyMeasurable)
      (Eventually.of_forall (hdom hg ho))
  have h2 : ∀ x, ‖P.mass f * (W (P.T x) * g x) - W x * g x‖ ≤ (5 * P.loss) * g x := by
    intro x
    by_cases hx : x ∈ Q n
    · rw [Real.norm_eq_abs, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (hg.nonneg x)]
      apply mul_le_mul_of_nonneg_right _ (hg.nonneg _)
      have he : P.mass f * W (P.T x) - W x =
          W (P.T x) - W x - (1-P.mass f) * W (P.T x) := by ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (P.mass_le hf))]
      linarith [hm x hx, mul_le_of_le_one_right (sub_nonneg.mpr (P.mass_le hf)) (hb _ (P.maps hx))]
    simp [ho _ hx]
  have h3 := hg.integrable.const_mul (5 * P.loss)
  have h4 : Integrable (fun x => P.mass f * (W (P.T x) * g x) - W x * g x) := by
    refine h3.mono' ?_ (Eventually.of_forall h2)
    exact (aestronglyMeasurable_const.mul ((hw.comp P.continuous_T).aestronglyMeasurable.mul
      hg.integrable.aestronglyMeasurable)).sub hj.aestronglyMeasurable
  have h5 : Integrable (fun x => P.mass f * (W (P.T x) * g x)) := by
    refine (h4.add hj).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  have h6 := (norm_integral_le_integral_norm _).trans (integral_mono h4.norm h3 h2)
  rw [Real.norm_eq_abs, integral_sub h5 hj, integral_const_mul, integral_const_mul, hg.mass,
    mul_one] at h6
  rw [← integral_add_compl P.region_meas hi, P.integral_inner f W hp, add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [h1,h6])

theorem off_inner {f : Density n} {e : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (hp : 0 < P.mass f) (hq : 1-P.loss ≤ P.mass f) (hd : Off f e) :
    Off (P.inner f) (e + 18*P.loss) := by
  let g := P.inner f
  have hg : IsLaw g := P.inner_law hf hp
  have ho : OnCube g := P.inner_onCube f
  have hm (i : Fin n) : |mean f i - mean g i| ≤ 6 * P.loss :=
    P.compare hf hc hp hq (continuous_apply i) (fun x hx => hx i)
      (fun x hx => by linarith [P.move_le x hx i, P.loss_nonneg])
  intro i j hij
  have hx : |cross f i j - cross g i j| ≤ 6 * P.loss := by
    refine P.compare hf hc hp hq ((continuous_apply i).mul (continuous_apply j)) ?_ ?_
    · intro x h
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h i)).trans (h j)
    intro x h
    rw [show P.T x i * P.T x j - x i * x j =
      (P.T x i-x i)*P.T x j + x i*(P.T x j-x j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [P.move_le x h i, P.move_le x h j,
      mul_le_of_le_one_right (abs_nonneg (P.T x i - x i)) (P.maps h j),
      mul_le_of_le_one_left (abs_nonneg (P.T x j - x j)) (h i)]
  have h' : |mean f i * mean f j - mean g i * mean g j| ≤ 12 * P.loss := by
    rw [show mean f i * mean f j - mean g i * mean g j =
      (mean f i - mean g i) * mean f j + mean g i * (mean f j - mean g j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [hm i, hm j, mul_le_of_le_one_left (abs_nonneg (mean f j-mean g j))
      (mean_abs hg ho i), mul_le_of_le_one_right (abs_nonneg (mean f i-mean g i)) (mean_abs hf hc j)]
  have h0 := hd i j hij
  rw [cross_cov hf hc, abs_le] at h0
  change |cov g i j| ≤ _
  rw [cross_cov hg ho, abs_le]
  rw [abs_le] at hx h'
  constructor <;> linarith

end Box


namespace Box
variable (P : Box n)

theorem band_cube (i : Fin n) :
    (∫ x : V n, (P.band i).indicator (fun _ => (1:ℝ)) (x i) * cube n x) = P.l i := by
  have hb : MeasurableSet (P.band i) := measurableSet_Icc.diff measurableSet_Icc
  have he : (fun t => line t * (P.band i).indicator (fun _ => (1:ℝ)) t) =
      (P.band i).indicator (fun _ => (1/2:ℝ)) := by
    ext t
    by_cases ht : t ∈ P.band i
    · simp [ht,line,abs_le.mpr ht.1]
    simp [ht]
  have hfin : volume (P.band i) < ⊤ :=
    lt_of_le_of_lt (measure_mono (show P.band i ⊆ Icc (-1:ℝ) 1 from sdiff_subset))
      measure_Icc_lt_top
  have hi : Integrable (fun t => line t * (P.band i).indicator (fun _ => (1:ℝ)) t) := by
    rw [he]
    exact (integrableOn_const hfin.ne).integrable_indicator hb
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := (lift_line (a := (P.band i).indicator (fun _ => (1:ℝ))) i hi).2
    rw [he, integral_indicator hb, setIntegral_const, smul_eq_mul, P.band_vol] at h
    simp_rw [mul_comm _ (cube (n+1) _)]
    linarith only [h]

theorem mass_bound {F : Density n} {a : ℝ} (hi : Integrable F) (hn : ∀ y, 0 ≤ F y)
    (ho : OnCube F) (hd : Dom2 F a) :
    (∫ y, F y) - a * P.loss ≤ P.mass F ∧ P.mass F ≤ ∫ y, F y := by
  refine ⟨?_, setIntegral_le_integral hi (Eventually.of_forall hn)⟩
  have h1 : (∫ y in P.regionᶜ, F y) ≤ a * P.loss := by
    rw [P.pieces_sum hi ho, loss, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let W := fun x : V n => (P.band i).indicator (fun _ => (1:ℝ)) (x i)
    have hb : MeasurableSet (P.band i) := measurableSet_Icc.diff measurableSet_Icc
    have hw : Measurable W := (measurable_const.indicator hb).comp (measurable_pi_apply i)
    have h := hd i i W (fun x y h _ => by unfold W; rw [h]) hw
      (by intro x _; unfold W; simp only [indicator]; split <;> norm_num)
    have he : (∫ x, W x * cube n x) = P.l i := P.band_cube i
    rw [he] at h
    refine le_trans ?_ h
    have hw' : (fun x => W x * F x) = {x : V n | x i ∈ P.band i}.indicator F := by
      ext x
      by_cases ht : x i ∈ P.band i <;> simp [W, indicator, ht]
    rw [hw']
    refine integral_mono (hi.indicator (P.piece_meas i))
      (hi.indicator (hb.preimage (measurable_pi_apply i))) ?_
    intro x
    by_cases ht : x i ∈ P.band i
    · by_cases hy : x ∈ P.prior i <;> simp [piece, ht, hy, hn]
    simp [piece, ht]
  unfold mass
  linarith only [h1, integral_add_compl P.region_meas hi]

end Box

namespace Box
variable (P : Box (n+1))

def deleteCoord (i : Fin (n+1)) : Box n where
  l j := P.l (i.succAbove j)
  center j := P.center (i.succAbove j)
  le j := P.le (i.succAbove j)
  lt j := P.lt (i.succAbove j)

def rescale (i : Fin (n+1)) (t : ℝ) := P.center i + (1-P.l i)*t

theorem rescale_mem (i : Fin (n+1)) {t : ℝ} (ht : |t| ≤ 1) :
    P.rescale i t ∈ P.keep i ∧ |P.rescale i t| ≤ 1 := by
  rw [P.mem_keep, rescale, add_sub_cancel_left, abs_mul, abs_of_pos (sub_pos.mpr (P.lt i))]
  have h := mul_le_of_le_one_right (sub_pos.mpr (P.lt i)).le ht
  refine ⟨h,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_of_pos (sub_pos.mpr (P.lt i))]
  linarith [P.le i]

theorem rescale_ae (i : Fin (n+1)) {W : ℝ → Prop} (h : ∀ᵐ t, W t) :
    ∀ᵐ t, W (P.rescale i t) := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (sub_pos.mpr (P.lt i)).ne'
  exact ((quasiMeasurePreserving_add_left volume (P.center i)).comp hm).tendsto_ae.eventually h

theorem omit_loss (i : Fin (n+1)) : (P.deleteCoord i).loss ≤ P.loss := by
  unfold loss
  rw [Fin.sum_univ_succAbove P.l i]
  exact le_add_of_nonneg_left (P.l_nonneg i)

theorem rescale_marginal (f : Density (n+1)) (i : Fin (n+1)) {t : ℝ} (ht : |t| ≤ 1) :
    marginal (P.inner f) i t = ((1-P.l i) / P.mass f) *
      (P.deleteCoord i).mass (sectionAt f i (P.rescale i t)) := by
  have hv : P.vol = (1-P.l i) * (P.deleteCoord i).vol :=
    Fin.prod_univ_succAbove (fun j => 1-P.l j) i
  have he (y : V n) : P.T (i.insertNth t y) =
      i.insertNth (P.rescale i t) ((P.deleteCoord i).T y) := by
    ext j
    revert j
    rw [i.forall_iff_succAbove]
    simp [T, deleteCoord, rescale]
  have hmem (y : V n) : i.insertNth t y ∈ Q (n+1) ↔ y ∈ Q n := by
    simp [Q, i.forall_iff_succAbove, ht]
  have hF : sectionAt (P.inner f) i t = (Q n).indicator
      (fun y => P.vol / P.mass f * f (P.T (i.insertNth t y))) := by
    ext y
    by_cases hy : y ∈ Q n <;> simp [sectionAt, inner, indicator, hmem, hy]
  rw [marginal, hF, integral_indicator (Q_closed n).measurableSet]
  unfold mass
  rw [(P.deleteCoord i).integral, ← integral_const_mul]
  refine setIntegral_congr_fun (Q_closed n).measurableSet fun y hy => ?_
  rw [sectionAt, he, hv]
  ring


def Kept (f : Density (n+1)) (σ : ℝ) : Prop :=
  ∀ i, ∀ᵐ t, t ∈ P.keep i → 1-σ ≤ 2 * marginal f i t

theorem flat_inner {f : Density (n+1)} {s : ℝ}
    (hf : IsLaw f) (ho : OnCube f) (hs : 0 < s) (hs1 : s ≤ 1)
    (hl : P.loss ≤ s/50) (hq : 1-P.loss ≤ P.mass f)
    (hk : P.Kept f (s/2))
    (hd : ∀ i, ∀ᵐ t, |t| ≤ 1 → 2 * marginal f i t ≤ 1+s/50 ∧
      Dom2 (sectionAt f i t) ((1+s/50)/2)) : Flat (P.inner f) s := by
  intro i
  have hi : ∀ᵐ t, Integrable (sectionAt f i t) :=
    ((split_integrable_iff f i).mpr hf.integrable).prod_right_ae
  filter_upwards [P.rescale_ae i (hk i), P.rescale_ae i (hd i), P.rescale_ae i hi]
    with t hkt hdt hit
  intro ht
  obtain ⟨hmem, hab⟩ := P.rescale_mem i ht
  obtain ⟨hupper,hdom⟩ := hdt hab
  let F := sectionAt f i (P.rescale i t)
  let R := P.deleteCoord i
  have hFo : OnCube F := by
    intro y hy
    apply ho
    intro hx
    exact hy (fun j => by simpa using hx (i.succAbove j))
  obtain ⟨h₁,h₂⟩ := R.mass_bound hit (fun y => hf.nonneg _) hFo hdom
  change marginal f i (P.rescale i t) - (1+s/50)/2 * R.loss ≤ R.mass F at h₁
  change R.mass F ≤ marginal f i (P.rescale i t) at h₂
  have hr : R.loss ≤ s/50 := (P.omit_loss i).trans hl
  have hb : (1+s/50)/2 * R.loss ≤ s/50 :=
    (mul_le_of_le_one_left R.loss_nonneg (by linarith)).trans hr
  have hp : 0 < P.mass f := by linarith
  rw [shift, P.rescale_marginal f i ht, abs_le]
  have hq1 := P.mass_le hf
  have hli := (P.l_le i).trans hl
  have hm : 1 - s/2 - 2*(s/50) ≤ 2 * R.mass F := by linarith only [hkt hmem, h₁,hb]
  have he : 2 * ((1 - P.l i) / P.mass f * R.mass F) =
      (1 - P.l i) * (2 * R.mass F) / P.mass f := by ring
  rw [he, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · have hh := mul_le_mul (show 1-s/50 ≤ 1-P.l i by linarith) hm
      (by linarith) (sub_pos.mpr (P.lt i)).le
    nlinarith
  · have hh := mul_le_of_le_one_left (show 0 ≤ 2 * R.mass F by linarith)
      (show 1-P.l i ≤ 1 by linarith [P.l_nonneg i])
    nlinarith [mul_le_mul_of_nonneg_left (show 1-s/50 ≤ P.mass f by linarith)
      (show 0 ≤ s+1 by linarith)]

end Box

/-- Interval selection before trimming. No change-of-measure assertions. -/
def ThinBoxes (B : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → z B f ≤ δ →
      ∃ P : Box (m+1), P.loss ≤ t ∧ P.Clipped f σ ∧ P.Kept f σ

theorem prepare {B ρ : ℝ} (ht : ThinBoxes B) (hf : FlatProjections B ρ) : BoxPrep B ρ := by
  intro s hs hs1 t ht'
  obtain ⟨d₀,hd₀,h₀⟩ := ht (s/2) (by positivity) (by linarith) (min t (s/50)) (by positivity)
  obtain ⟨d₁,hd₁,h₁⟩ := hf (s/50) (by positivity)
  refine ⟨min d₀ d₁, by positivity, ?_⟩
  intro m f hg ho hp hz
  obtain ⟨P,hl,hclip,hkeep⟩ := h₀ f hg ho (hz.trans (min_le_left _ _))
  obtain ⟨hoff,hdom⟩ := h₁ f hg ho hp (hz.trans (min_le_right _ _))
  have hq := P.mass_lower hg ho (by positivity) hclip
  have hl1 := hl.trans (min_le_right _ _)
  refine ⟨P, hl.trans (min_le_left _ _), hclip, ?_, P.flat_inner hg ho hs hs1 hl1 hq hkeep hdom⟩
  intro i j hij
  exact (P.off_inner hg ho (by linarith) hq hoff i j hij).trans (by linarith)

end Affinity
end Diagonal

