-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeRough
public import Diagonal.EscapeAssembly
public import Diagonal.EscapeJoint
public import Diagonal.EscapePlane
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! The interior density anchors can be deduced from Theorem 1.4 itself
in dimension one. The prior, rough estimate is independent of the anchors,
so this use of the theorem does not depend on the sharp secant. -/

variable {g : ℝ → ℝ} {p B C : ℝ}

def lift1 (g : ℝ → ℝ) : Density 1 := fun x => g (x 0)

theorem one_int (φ : ℝ → ℝ) : (∫ x : V 1, φ (x 0)) = ∫ t, φ t := by
  simpa using integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin 1 => ℝ)
    (fun _ => φ)

theorem one_Q (x : V 1) : x ∈ Q 1 ↔ x 0 ∈ Icc (-1 : ℝ) 1 := by
  simp [Q, abs_le]

theorem one_outer (x : V 1) : x ∈ (Q 1)ᶜ ↔ x 0 ∈ outer := by
  simp [Q, outer]

theorem one_escape (φ : ℝ → ℝ) :
    (∫ x : V 1 in (Q 1)ᶜ, φ (x 0)) = ∫ t in outer, φ t := by
  rw [← integral_indicator (closedQ _).measurableSet.compl, ← integral_indicator measurable_outer,
    ← one_int (outer.indicator φ)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ (Q 1)ᶜ
  · rw [indicator_of_mem hx, indicator_of_mem ((one_outer _).mp hx)]
  rw [indicator_of_notMem hx, indicator_of_notMem (mt (one_outer _).mpr hx)]

theorem one_law (h : RealLaw g p) (hu : UpperSemicontinuous g) : IsLaw (lift1 g) := by
  refine ⟨fun x => h.nn _, (one_int g).trans h.norm, hu.comp (continuous_apply _), ?_⟩
  constructor
  · intro x hx y hy a b ha hb hab
    exact h.logconc.1 (show 0 < g (x 0) from hx) (show 0 < g (y 0) from hy) ha hb hab
  intro x hx y hy a b ha hb hab
  exact h.logconc.2 (show 0 < g (x 0) from hx) (show 0 < g (y 0) from hy) ha hb hab

theorem one_moments (_hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    {i : Fin n} (hm : Coord f i g) :
    Centered (lift1 g) ∧ UnitVar (lift1 g) ∧ (∫ t, t ^ 2 * g t) = 1 / 3 := by
  have h1 : (∫ t, t * g t) = 0 := by
    rw [← hm (fun t => t) measurable_id]
    exact congrFun hc i
  have h2 : (∫ t, t ^ 2 * g t) = 1 / 3 :=
    (hm (fun t => t ^ 2) (by fun_prop)).symm.trans (full_sq hc hv i)
  have hm' : Centered (lift1 g) := by
    funext j
    have he : j = 0 := Subsingleton.elim _ _
    subst j
    exact (one_int (fun t => t * g t)).trans h1
  refine ⟨hm', ?_, h2⟩
  intro j
  have he : j = 0 := Subsingleton.elim _ _
  subst j
  simp only [cov, Matrix.of_apply, show mean (lift1 g) = 0 from hm', sub_zero]
  simpa [lift1, pow_two] using (one_int (fun t => t ^ 2 * g t)).trans h2

theorem one_tail (h : RealLaw g p) (hp : p ≤ 1/128)
    (hvar : (∫ t, t ^ 2 * g t) = 1/3) :
    escape (lift1 g) = p ∧ total (lift1 g) = p ∧ Directional (lift1 g) 72 := by
  have he : escape (lift1 g) = p := (one_escape g).trans h.tail
  have hs : tail (0 : Fin 1) = (Q 1)ᶜ := by ext x; exact (one_outer x).symm
  have hp' : coordEscape (lift1 g) 0 = p := by
    change (∫ x in tail 0, lift1 g x) = p
    rw [hs]; exact he
  refine ⟨he, by simpa [total] using hp', ?_⟩
  intro j v
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [hs, hp']
  have hi := one_escape (fun t => (v 0 * t) ^ 2 * g t)
  have h1 : (∫ t in outer, (v 0 * t) ^ 2 * g t) = (v 0)^2 * ∫ t in outer, t^2 * g t := by
    simp_rw [mul_pow, mul_assoc, integral_const_mul]
  rw [h1] at hi
  simp only [proj, Fin.sum_univ_one, len2, lift1]
  rw [hi, mul_comm (72*p)]
  exact mul_le_mul_of_nonneg_left (h.rough hp hvar) (sq_nonneg _)

def flatConst (C : ℝ) := 1 + C * (148 * 72)

theorem scalar_tv (hl : LinearAt ((1+(1:ℝ)/2)/2) C) (hC : 0 < C)
    (hi : ScalarInput) (h : RealLaw g p) (hu : UpperSemicontinuous g)
    (hc : Centered (lift1 g)) (hv : UnitVar (lift1 g))
    (hvar : (∫ t, t ^ 2 * g t) = 1/3) (hp : p ≤ 1 / 17280) :
    tv (lift1 g) (cube 1) ≤ flatConst C * p := by
  obtain ⟨he, hs, hd⟩ := one_tail h (by linarith) hvar
  have hf := one_law h hu
  have hpair : Pair (lift1 g) (1/2) := fun i j hij => (hij (Subsingleton.elim i j)).elim
  have hs' : total (lift1 g) ≤ 2 * escape (lift1 g) := by
    rw [hs, ← he]; linarith [escape_nn hf]
  have ht := small_tv (by decide) hf hc hv (by norm_num) (by norm_num) hpair hC hl
    (hi hf) (by norm_num) hd hs' (by rw [he]; linarith)
  rw [he] at ht
  exact ht

def ref1 : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator (fun _ => 1/2)

theorem tv_one (g : ℝ → ℝ) :
    tv (lift1 g) (cube 1) = (∫ t, |g t - ref1 t|) / 2 := by
  have href (x : V 1) : cube 1 x = ref1 (x 0) := by
    by_cases hx : x ∈ Q 1
    · rw [cube_eq_on hx, ref1, indicator_of_mem ((one_Q x).mp hx)]
      norm_num
    rw [cube_off_Q x hx, ref1, indicator_of_notMem (mt (one_Q x).mpr hx)]
  simp_rw [tv, lift1, href]
  rw [one_int (fun t => |g t - ref1 t|)]

theorem interval_high (h : RealLaw g p) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hlen : 8 * tv (lift1 g) (cube 1) < b-a) :
    ∃ s ∈ Icc a b, 1/4 ≤ g s := by
  have hab : a ≤ b := by linarith [tv_nonneg (lift1 g) (cube 1)]
  have h0 : Integrable ref1 :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have h1 : Integrable (fun t => |g t - ref1 t|) := (h.int.sub h0).abs
  by_contra! hn
  have h2 : (∫ _ : ℝ in Icc a b, (1:ℝ)/4) ≤ ∫ t in Icc a b, |g t - ref1 t| := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => by norm_num)) h1.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx' : x ∈ Icc (-1:ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
    change (1:ℝ)/4 ≤ |g x - ref1 x|
    rw [ref1, indicator_of_mem hx']
    linarith [hn x hx, neg_le_abs (g x - 1/2)]
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab] at h2
  have hh := h2.trans (setIntegral_le_integral h1 (Eventually.of_forall (fun x => abs_nonneg _)))
  rw [tv_one] at hlen
  linarith only [hh, hlen]

theorem edge_high (h : RealLaw g p) {z : ℝ}
    (hz : |z| < 1 - 8 * tv (lift1 g) (cube 1)) : 1/4 ≤ g z := by
  obtain ⟨a, ha, hga⟩ := interval_high (a := -1) (b := z) h le_rfl
    (by linarith [le_abs_self z, tv_nonneg (lift1 g) (cube 1)]) (by linarith [neg_le_abs z])
  obtain ⟨b, hb, hgb⟩ := interval_high (a := z) (b := 1) h
    (by linarith [neg_le_abs z, tv_nonneg (lift1 g) (cube 1)]) le_rfl (by linarith [le_abs_self z])
  have hc := (h.logconc.convex_ge (Real.log (1/4))).ordConnected
  have hz' := hc.out ⟨show 0 < g a by linarith, Real.log_le_log (by norm_num) hga⟩
    ⟨show 0 < g b by linarith, Real.log_le_log (by norm_num) hgb⟩
    (show z ∈ Icc a b from ⟨ha.2, hb.1⟩)
  exact (Real.log_le_log_iff (by norm_num : (0:ℝ) < 1/4) hz'.1).mp hz'.2


theorem one_upper (h : RealLaw g p) (hu : UpperSemicontinuous g)
    (ht : tv (lift1 g) (cube 1) ≤ 1 / 32) (x : ℝ) : g x ≤ 16 := by
  let s := Icc (-(1:ℝ)/2) (1/2)
  have hs : MeasurableSet s := measurableSet_Icc
  obtain ⟨hi, he⟩ := mid_integral h.int x
  have hle : (∫ _t in s, Real.sqrt (g x) / 2) ≤ ∫ t in s, g ((x+t)/2) := by
    apply integral_mono_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne) hi.integrableOn
    filter_upwards [ae_restrict_mem hs] with y hy
    have hg := edge_high (z := y) h (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hm : g x * g y ≤ g ((x+y)/2) ^ 2 := by
      have h1 := midpoint_lower (one_law h hu) (fun _ => x) (fun _ => y)
      simpa [lift1, div_eq_mul_inv, mul_comm] using h1
    change Real.sqrt (g x) / 2 ≤ g ((x+y)/2)
    apply le_of_sq_le_sq _ (h.nn _)
    rw [div_pow, Real.sq_sqrt (h.nn _)]
    linarith only [hm, mul_le_mul_of_nonneg_left hg (h.nn x)]
  have ht' := hle.trans (setIntegral_le_integral hi (Eventually.of_forall fun t => h.nn _))
  rw [he, h.norm, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num : -(1:ℝ)/2 ≤ 1/2)] at ht'
  have h4 : Real.sqrt (g x) ≤ 4 := by linarith
  exact (Real.sqrt_le_iff.mp h4).2.trans_eq (by norm_num)

theorem one_anchors (hl : LinearAt ((1+(1:ℝ)/2)/2) C) (hC : 0 < C) (hi : ScalarInput)
    (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (i : Fin n)
    (hu : UpperSemicontinuous g) (hn : ∀ t, 0 ≤ g t) (hb : 16 ≤ B)
    (hlc : ConcaveOn ℝ {t | 0 < g t} (fun t => Real.log (g t))) (hm : Coord f i g)
    (hB : 32 * flatConst C < B) (hp : coordEscape f i ≤ 1 / 17280)
    (hsmall : B * coordEscape f i ≤ 1) : One g (coordEscape f i) B := by
  have hnorm := hm (fun _ => 1) measurable_const
  simp only [one_mul, hf.mass] at hnorm
  have he := hm (outer.indicator (fun _ => 1)) (measurable_const.indicator measurable_outer)
  have h1 (x : V n) : outer.indicator (fun _ => (1:ℝ)) (x i) * f x =
      (tail i).indicator f x := by
    by_cases hx : x ∈ tail i
    · rw [indicator_of_mem hx, indicator_of_mem (show x i ∈ outer from hx), one_mul]
    rw [indicator_of_notMem hx, indicator_of_notMem (show x i ∉ outer from hx), zero_mul]
  have h2 (x : ℝ) : outer.indicator (fun _ => (1:ℝ)) x * g x =
      outer.indicator g x := by by_cases hx : x ∈ outer <;> simp [hx]
  simp_rw [h1, h2, integral_indicator (measurableTail i), integral_indicator measurable_outer] at he
  have hg : RealLaw g (coordEscape f i) := ⟨hn, hnorm.symm, he.symm, hlc⟩
  obtain ⟨hc', hv', hvar⟩ := one_moments hf hc hv hm
  have ht := scalar_tv hl hC hi hg hu hc' hv' hvar hp
  have hh (hp' : 0 < coordEscape f i) :
      |1 - B * coordEscape f i| < 1 - 8 * tv (lift1 g) (cube 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hsmall)]
    have h8 : 8 * flatConst C < B := by linarith
    linarith only [ht, mul_lt_mul_of_pos_right h8 hp']
  have ht' : tv (lift1 g) (cube 1) ≤ 1/32 := by
    linarith only [ht, hsmall, mul_le_mul_of_nonneg_right hB.le (coord_nn hf i)]
  exact ⟨hn, fun x => (one_upper hg hu ht' x).trans hb, hg.norm, hg.tail, hlc, fun hp' => edge_high hg (hh hp'),
    fun hp' => edge_high hg (by rw [abs_neg]; exact hh hp')⟩

end Escape
end Diagonal
