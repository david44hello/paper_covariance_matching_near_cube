-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsProjection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open Escape
/-! The secant in EscapeProfile, with a tail budget instead of a tail identity.
The budget includes the interval mass with retention less than three quarters. -/
structure Profile (g : ℝ → ℝ) (p B : ℝ) : Prop where
  nn : ∀ t, 0 ≤ g t
  bounded : ∀ t, g t ≤ B
  norm : (∫ t, g t) = 1
  tail : (∫ t in outer, g t) ≤ p
  logconc : ConcaveOn ℝ {t | 0 < g t} (fun t => Real.log (g t))
  right : 0 < p → 1 / 4 ≤ g (1 - B * p)
  left : 0 < p → 1 / 4 ≤ g (-(1 - B * p))

variable {g : ℝ → ℝ} {p B : ℝ}

theorem Profile.reflect (h : Profile g p B) : Profile (fun t => g (-t)) p B := by
  refine ⟨fun t => h.nn _, fun t => h.bounded _, (integral_neg_eq_self g volume).trans h.norm,
    ?_, ?_, h.left, fun hp => by simpa using h.right hp⟩
  · rw [← integral_indicator measurable_outer]
    refine le_trans ?_ h.tail
    rw [← integral_indicator measurable_outer, ← integral_neg_eq_self (outer.indicator g) volume]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 1 < |x| <;> simp [outer, indicator, hx]
  · have he (x y a b : ℝ) : -(a • x + b • y) = a • (-x) + b • (-y) := by simp; ring
    constructor
    · intro x hx y hy a b ha hb hab
      change 0 < g (-(a • x + b • y))
      rw [he]
      exact h.logconc.1 (show 0 < g (-x) from hx) (show 0 < g (-y) from hy) ha hb hab
    intro x hx y hy a b ha hb hab
    simp only [he]
    exact h.logconc.2 (show 0 < g (-x) from hx) (show 0 < g (-y) from hy) ha hb hab

theorem Profile.low (h : Profile g p B) (hp : 0 < p) :
    ∃ y, 1 < y ∧ y < 1 + 16 * p ∧ g y ≤ 1 / 8 := by
  let s := Ioo 1 (1+16*p)
  have hi : Integrable g := Integrable.of_integral_ne_zero (h.norm.trans_ne one_ne_zero)
  have hs : s ⊆ outer := fun y hy => lt_of_lt_of_le hy.1 (le_abs_self _)
  have hle := setIntegral_mono_set hi.integrableOn (Eventually.of_forall h.nn)
    (Eventually.of_forall hs)
  have hle' := hle.trans h.tail
  by_contra! ht
  have h1 : (∫ _ : ℝ in s, (1:ℝ)/8) ≤ ∫ t in s, g t := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => by norm_num)) hi.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet s from measurableSet_Ioo)] with y hy
    exact (ht y hy.1 hy.2).le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith : 1 ≤ 1+16*p)] at h1
  linarith only [h1,hle',hp]

theorem Profile.decay (h : Profile g p B) (hp : 0 < p) (hB : 1 ≤ B) (x : ℝ) (hx : 0 ≤ x) :
    g x ≤ height B * kernel (width B * p) x := by
  have hw := width_pos hB
  have hw' := mul_pos hw hp
  have hb : 0 < B := by linarith
  obtain ⟨y, hy, hy', hgy⟩ := h.low hp
  let s := 1 - B * p
  have hs : s < 1 := sub_lt_self _ (mul_pos hb hp)
  have hsy : s < y := hs.trans hy
  have hgs : 1/4 ≤ g s := h.right hp
  have hgs' : 0 < g s := by linarith
  unfold height kernel
  rw [mul_assoc, ← Real.exp_add]
  rcases le_or_gt x y with hxy | hxy
  · have he : excess x ≤ width B * p := by
      unfold excess width
      rw [abs_of_nonneg hx]
      exact max_le (by nlinarith [mul_pos hb hp]) hw'.le
    have ha : 0 ≤ 1 + -(excess x / (width B * p)) := by
      linarith [(div_le_one hw').mpr he]
    exact (h.bounded x).trans (le_mul_of_one_le_right hb.le (Real.one_le_exp_iff.mpr ha))
  rcases (h.nn x).eq_or_lt with hz | hgx
  · rw [← hz]; positivity
  have hgy' : 0 < g y :=
    h.logconc.1.ordConnected.out (show s ∈ {t | 0 < g t} from hgs')
      (show x ∈ {t | 0 < g t} from hgx) (show y ∈ Icc s x from ⟨hsy.le, hxy.le⟩)
  have hlog : 1/2 ≤ Real.log (g s) - Real.log (g y) := by
    have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ g s / g y from
      (le_div_iff₀ hgy').mpr (by linarith))
    rw [Real.log_div hgs'.ne' hgy'.ne'] at h1
    linarith [Real.log_two_gt_d9]
  have hsl := h.logconc.neg.secant_mono_aux2
    (show s ∈ {t | 0 < g t} from hgs') (show x ∈ {t | 0 < g t} from hgx) hsy hxy
  simp only [Pi.neg_apply, neg_sub_neg] at hsl
  have hleft : 1 / (width B * p) ≤ (Real.log (g s) - Real.log (g y)) / (y-s) := by
    rw [div_le_div_iff₀ hw' (sub_pos.mpr hsy)]
    have hh := mul_le_mul_of_nonneg_right hlog hw'.le
    unfold s width at *
    linarith only [hh, hy']
  have hright := (le_div_iff₀ (sub_pos.mpr (hsy.trans hxy))).mp (hleft.trans hsl)
  have hle : excess x ≤ x - s := by
    unfold excess; rw [abs_of_nonneg hx]
    exact max_le (by linarith) (by linarith)
  apply (Real.log_le_log_iff hgx (by positivity)).mp
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hm := div_le_div_of_nonneg_right hle hw'.le
  rw [one_div, inv_mul_eq_div] at hright
  linarith only [hright, hm, Real.log_le_log hgs' (h.bounded s)]

theorem Profile.tail_bound (h : Profile g p B) (hp : 0 < p) (hB : 1 ≤ B) (x : ℝ) :
    g x ≤ height B * kernel (width B * p) x := by
  rcases le_total 0 x with hx | hx
  · exact h.decay hp hB x hx
  simpa [kernel, excess] using h.reflect.decay hp hB (-x) (neg_nonneg.mpr hx)



open Affinity OneDim.Projection

theorem mid_of_log {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < a → 0 < b → 0 < c ∧
      (1:ℝ)/2*Real.log a + (1:ℝ)/2*Real.log b ≤ Real.log c) :
    a*b ≤ c^2 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact sq_nonneg _
  rcases hb.eq_or_lt with h'|h'
  · rw [← h',mul_zero]; exact sq_nonneg _
  obtain ⟨hpos,hle⟩ := hl h h'
  apply (Real.log_le_log_iff (mul_pos h h') (pow_pos hpos _)).mp
  rw [Real.log_mul h.ne' h'.ne',Real.log_pow]
  push_cast
  linarith

/-- Test a midpoint inequality against retained mass. Only the retained
density must be bounded, and it is dominated by the cube projection. -/
theorem midpoint_test {z : ℝ} (hz : 0 ≤ z) {u v : ℝ → ℝ} (hu : Integrable u)
    (hv : Integrable v) (hn : ∀ y, 0 ≤ v y) (y : ℝ)
    (h : ∀ t, z * (u t)^2 ≤ v ((y+t)/2)^2) :
    Real.sqrt z * (∫ t, u t) ≤ 2 * ∫ t, v t := by
  obtain ⟨hi,he⟩ := mid_integral hv y
  rw [← he, ← integral_const_mul]
  refine integral_mono (hu.const_mul _) hi fun t => ?_
  apply le_of_sq_le_sq _ (hn _)
  rw [mul_pow, Real.sq_sqrt hz]
  exact h t

def retain (K : Set (V n)) : Density n := K.indicator (cube n)

theorem retain_le (K : Set (V n)) (x : V n) : retain K x ≤ cube n x := by
  by_cases hx : x ∈ K <;> simp [retain,hx,cube_nonneg]

theorem retain_nn (K : Set (V n)) (x : V n) : 0 ≤ retain K x :=
  indicator_nonneg (fun _ _ => cube_nonneg _) _

theorem retain_bounded {K : Set (V n)} (hK : Body K) : Bounded 1 (retain K) := by
  have he (x : V n) : 0 < retain K x ↔ x ∈ K ∩ Q n := by
    by_cases hx : x ∈ K <;> by_cases hq : x ∈ Q n <;>
      simp [retain,cube,uniform,hx,hq,volume_Q]
  refine ⟨one_pos, retain_nn _, fun x hx => ((he x).mp hx).2,
    (cube_isLaw _).upper.measurable.indicator hK.1.measurableSet,
    ⟨(volume.real (Q n))⁻¹,fun x => (retain_le K x).trans ?_⟩,?_⟩
  · by_cases hx : x ∈ Q n <;> simp [cube,uniform,hx,volume_Q]
  rw [show {x | 0 < retain K x} = K ∩ Q n from Set.ext he]
  refine ⟨hK.2.1.inter (Q_body _).2.1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [retain,indicator_of_mem hx.1,indicator_of_mem hy.1,
    indicator_of_mem (hK.2.1 hx.1 hy.1 ha hb hab)]
  exact (cube_isLaw _).concave.2
    ((lt_of_lt_of_le ((he _).mpr hx) (retain_le K x)))
    ((lt_of_lt_of_le ((he _).mpr hy) (retain_le K y))) ha hb hab

theorem retain_dom {K : Set (V n)} (hv : volume.real K = 2^n) (x : V n) :
    retain K x ≤ uniform K x := by
  by_cases hx : x ∈ K <;> by_cases hq : x ∈ Q n <;>
    simp [retain,uniform,cube,hx,hq,hv,volume_Q]

theorem retained_mass {K : Set (V n)} (hK : Body K) (hv : volume.real K = 2^n) :
    (∫ x, retain K x) = 1 - tv (uniform K) (cube _) := by
  rw [tv_overlap hK.isLaw (cube_isLaw _), sub_sub_cancel]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hp : 0 ≤ ((2:ℝ)^n)⁻¹ := by positivity
  by_cases hx : x ∈ K <;> by_cases hq : x ∈ Q n <;>
    simp [retain,uniform,cube,hx,hq,hv,volume_Q,hp]

variable {K : Set (V (n+1))}

theorem retained_projection (hK : Body K) (hv : volume.real K = 2^(n+1))
    (i : Fin (n+1)) (t : ℝ) :
    (marginal (retain K) i t)^2 ≤ marginal (uniform K) i t ∧
    marginal (retain K) i t ≤ marginal (uniform K) i t := by
  obtain ⟨R,hf⟩ := body_bounded hK
  have ht := (retain_bounded hK).slice i t
  have hle : marginal (retain K) i t ≤ marginal (uniform K) i t :=
    integral_mono ht.int (hf.slice i t).int (fun _ => retain_dom hv _)
  have hc : marginal (retain K) i t ≤ 1 := by
    refine (integral_mono ht.int (cube_integrable n) ?_).trans_eq (cube_mass _)
    intro y
    refine (retain_le _ _).trans ?_
    rw [cube_split]
    exact mul_le_of_le_one_left (cube_nonneg y) (by unfold line; split <;> norm_num)
  have hp : 0 ≤ marginal (retain K) i t := integral_nonneg ht.nn
  exact ⟨(by nlinarith [mul_le_of_le_one_right hp hc]), hle⟩

theorem marginal_sup (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/2) (i : Fin (n+1)) (x : ℝ) :
    marginal (uniform K) i x ≤ 16 := by
  obtain ⟨R,hf⟩ := body_bounded hK
  let g := marginal (uniform K) i
  have hn (t) : 0 ≤ g t := marginal_nonneg hK.isLaw i t
  have hr : Integrable (marginal (retain K) i) :=
    ((split_integrable_iff _ i).mpr (retain_bounded hK).int).integral_prod_left
  have hm := midpoint_test (hn x) hr (marginal_integrable hK.isLaw i) hn x (fun t => by
    refine (mul_le_mul_of_nonneg_left (retained_projection hK hv i t).1 (hn x)).trans ?_
    apply mid_of_log (hn x) (hn t)
    intro h1 h2
    have hc := marginal_lc hf i
    rw [show (x+t)/2 = (1/2:ℝ) • x + (1/2:ℝ) • t by simp; ring]
    exact ⟨hc.1 h1 h2 (by norm_num) (by norm_num) (by norm_num),
      hc.2 h1 h2 (by norm_num) (by norm_num) (by norm_num)⟩)
  have he : (∫ t, marginal (retain K) i t) = 1 - tv (uniform K) (cube _) :=
    (integrate_split (retain_bounded hK).int i).symm.trans (retained_mass hK hv)
  rw [he, marginal_mass hK.isLaw] at hm
  have hl : Real.sqrt (g x) ≤ 4 := by
    linarith only [hm,mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (g x))]
  change g x ≤ _
  nlinarith [Real.sqrt_nonneg (g x), Real.sq_sqrt (hn x)]

theorem good_interval (hK : Body K) (i : Fin (n+1)) {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hlen : 2 * lost K i < b-a) :
    ∃ t ∈ Icc a b, 1/4 ≤ marginal (retain K) i t := by
  have hab : a ≤ b := by linarith [lost_nn (K := K) i]
  by_contra! h
  have hl (t) (ht : t ∈ Icc a b) : line t = 1/2 :=
    ite_eq_left (abs_le.mpr ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have hs : Icc a b ⊆ low K i := by
    intro t ht
    have hret := ((retain_bounded hK).slice i t).int
    have hmiss : Integrable (sectionAt (miss K) i t) := by
      have he : sectionAt (miss K) i t =
          (insert i t ⁻¹' Kᶜ).indicator (fun y => line t * cube _ y) := by
        ext y
        simp only [sectionAt, miss, indicator, cube_split]
        rfl
      have hi : Continuous (insert i t) := by
        apply continuous_pi
        rw [i.forall_iff_succAbove]
        simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
        exact ⟨continuous_const,fun j => continuous_apply j⟩
      rw [he]
      exact ((cube_integrable _).const_mul _).indicator (hi.measurable hK.1.measurableSet.compl)
    have he : marginal (retain K) i t + marginal (miss K) i t = 1/2 := by
      rw [marginal, marginal, ← integral_add hret hmiss]
      have he (y : V n) :
          sectionAt (retain K) i t y + sectionAt (miss K) i t y = line t * cube n y := by
        unfold sectionAt retain miss
        by_cases hy : (i.insertNth t y : V (n+1)) ∈ K <;> simp [hy,cube_split]
      simp_rw [he, integral_const_mul, cube_mass, mul_one, hl t ht]
    change 1/8 < marginal (miss K) i t
    linarith [h t ht]
  have hu := setIntegral_mono_set line_integrable.integrableOn
    (Eventually.of_forall (fun t => show 0 ≤ line t by unfold line; split <;> norm_num))
    (Eventually.of_forall hs)
  rw [setIntegral_congr_fun measurableSet_Icc hl, setIntegral_const,
    Real.volume_real_Icc_of_le hab, smul_eq_mul] at hu
  unfold lost at hlen
  linarith

theorem anchor (hK : Body K) (i : Fin (n+1)) {z : ℝ} (hz : |z| < 1 - 2 * lost K i) :
    1/4 ≤ marginal (retain K) i z := by
  obtain ⟨a, ha, hga⟩ := good_interval (a := -1) (b := z) hK i le_rfl
    (by linarith [le_abs_self z,lost_nn (K:=K) i]) (by linarith [neg_le_abs z])
  obtain ⟨b, hb, hgb⟩ := good_interval (a := z) (b := 1) hK i
    (by linarith [neg_le_abs z,lost_nn (K:=K) i]) le_rfl (by linarith [le_abs_self z])
  let u := marginal (retain K) i
  have hc := ((marginal_lc (retain_bounded hK) i).convex_ge (Real.log (1/4))).ordConnected
  have hz' := hc.out ⟨show 0 < u a by unfold u; linarith, Real.log_le_log (by norm_num) hga⟩
    ⟨show 0 < u b by unfold u; linarith, Real.log_le_log (by norm_num) hgb⟩
    (show z ∈ Icc a b from ⟨ha.2, hb.1⟩)
  exact (Real.log_le_log_iff (by norm_num : (0:ℝ) < 1/4) hz'.1).mp hz'.2

theorem span_small (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (i : Fin (n+1)) : span K i ≤ 1/16 := by
  let l := ∑ j, lost K j
  have hl : 0 ≤ l := Finset.sum_nonneg (fun _ _ => lost_nn _)
  have hlow : l ≤ 32 * tv (uniform K) (cube _) := by
    rcases hl.eq_or_lt with h|h
    · rw [← h]; exact mul_nonneg (by norm_num) (tv_nonneg _ _)
    apply le_of_mul_le_mul_left _ h
    have hr := low_count hK hv
    change (l/4)^2 ≤ _ * (l+l^2) at hr
    nlinarith only [hr, mul_le_mul_of_nonneg_right hx (sq_nonneg l), sq_nonneg l]
  have hi : lost K i ≤ l := Finset.single_le_sum (f := lost K)
    (fun _ _ => lost_nn _) (Finset.mem_univ _)
  unfold span
  linarith only [hi,hlow,hx,(coord_le hK.isLaw i).trans (escape_le_tv hK.isLaw)]

theorem retained_anchor (hK : Body K) (i : Fin (n+1))
    (hp : 0 < span K i) (_hs : span K i ≤ 1/16) {z : ℝ} (hz : |z| ≤ 1 - 16 * span K i) :
    1/4 ≤ marginal (retain K) i z := by
  have hle : lost K i ≤ span K i := le_add_of_nonneg_right (coord_nn hK.isLaw i)
  exact anchor hK i (by linarith)

theorem profile (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (i : Fin (n+1)) :
    Profile (marginal (uniform K) i) (span K i) 16 := by
  obtain ⟨R,hf⟩ := body_bounded hK
  have hs := span_small hK hv hx i
  refine ⟨marginal_nonneg hK.isLaw i, marginal_sup hK hv (by linarith) i,
    marginal_mass hK.isLaw i, ?_, marginal_lc hf i, ?_, ?_⟩
  · rw [← cyl_int i hK.isLaw.integrable measurable_outer]
    exact le_add_of_nonneg_left (lost_nn _)
  · intro hp
    exact (retained_anchor hK i hp hs (le_of_eq (abs_of_nonneg (by linarith)))).trans
      (retained_projection hK hv i _).2
  · intro hp
    refine (retained_anchor hK i hp hs ?_).trans (retained_projection hK hv i _).2
    rw [abs_neg, abs_of_nonneg (by linarith)]

end Diagonal.Match.Shells
