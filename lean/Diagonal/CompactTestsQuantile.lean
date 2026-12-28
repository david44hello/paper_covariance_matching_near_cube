-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


/-! Quantile comparison on (0,1). The quantity e is the pointwise excess of the
Jacobian times the midpoint density, divided by the geometric endpoint mass. -/

def weight (s : ℝ) := min s (1-s)

theorem gap {p q w D : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 ≤ w)
    (hp' : w*p ≤ 2) (hq' : w*q ≤ 2) (hd : 0 ≤ D) :
    D + (w * |p-q|)^2 / 32 ≤ Real.exp D * ((p+q)/2) / Real.sqrt (p*q) - 1 := by
  let A := (p+q)/2
  let G := Real.sqrt (p*q)
  have hg : 0 < G := by unfold G; positivity
  have hg2 : G^2 = p*q := Real.sq_sqrt (by positivity)
  have ha : 0 < A := by unfold A; positivity
  have hga : G ≤ A := by
    apply le_of_sq_le_sq _ ha.le
    rw [hg2]
    unfold A
    nlinarith [sq_nonneg (p-q)]
  have hwa : w*A ≤ 2 := by unfold A; linarith
  have hwg := (mul_le_mul_of_nonneg_left hga hw).trans hwa
  have h1 : w * (A+G) * (w*G) ≤ 4*2 :=
    mul_le_mul (by rw [mul_add]; linarith) hwg (by positivity) (by norm_num)
  have h2 : (w * |p-q|)^2 * G ≤ 32 * (A-G) := by
    rw [mul_pow,sq_abs, show (p-q)^2 = 4*(A-G)*(A+G) by unfold A; linarith only [hg2]]
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hga)]
  rw [le_sub_iff_add_le,le_div_iff₀ hg]
  change _ ≤ Real.exp D * A
  linarith only [h2, mul_le_mul_of_nonneg_left hga hd,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp D) ha.le]

theorem integral_one (c : ℝ) : (∫ _ in Ioo (0:ℝ) 1, c) = c := by
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo]
  norm_num

theorem int_const {a b : ℝ} (c : ℝ) : IntegrableOn (fun _ => c) (Ioo a b) :=
  (continuous_const.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem ftc {a b : ℝ} {g g' : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hi : IntegrableOn g' (Ioo a b)) :
    (∫ x in Ioo a b, g' x) = g b - g a := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hi)
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at he

theorem adjacent {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {g : ℝ → ℝ}
    (hi : IntegrableOn g (Ioo 0 1)) :
    (∫ x in Ioo 0 r, g x) + (∫ x in Ioo r 1, g x) = ∫ x in Ioo (0:ℝ) 1, g x := by
  have h1 := hi.mono_set (Ioo_subset_Ioo le_rfl hr.2)
  have h2 := hi.mono_set (Ioo_subset_Ioo hr.1 le_rfl)
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.2).mpr h2)
  rwa [intervalIntegral.integral_of_le hr.1,intervalIntegral.integral_of_le hr.2,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at he

theorem weighted_L1 {g e : ℝ → ℝ}
    (hi : IntegrableOn e (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1))
    (h : ∀ s ∈ Ioo (0:ℝ) 1, (g s)^2 ≤ 32 * e s) :
    (∫ s in Ioo (0:ℝ) 1, g s)^2 ≤ 32 * ∫ s in Ioo (0:ℝ) 1, e s := by
  let L := ∫ s in Ioo (0:ℝ) 1, g s
  have him : IntegrableOn (fun x => L^2 + 32 * e x) (Ioo 0 1) :=
    (int_const _).add ((show Integrable e (volume.restrict (Ioo 0 1)) from hi).const_mul _)
  have hil : IntegrableOn (fun x => (2*L) * g x) (Ioo 0 1) :=
    (show Integrable g (volume.restrict (Ioo 0 1)) from hg).const_mul _
  have he := setIntegral_mono_on hil him measurableSet_Ioo (fun x hx => by
    linarith only [sq_nonneg (L-g x),h x hx])
  rw [integral_const_mul,integral_add (int_const _) (Integrable.const_mul hi _),
    integral_one,integral_const_mul] at he
  unfold L at he
  linarith


/-- Weighted variation controls oscillation from the mean at any interior
quantile. The integration by parts needs no endpoint derivative. -/
theorem oscillation {g p : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (p x) x)
    (hpc : ContinuousOn p (Ioo 0 1))
    (hi : IntegrableOn (fun s => weight s * |p s|) (Ioo 0 1))
    {r : ℝ} (hr : r ∈ Icc (1/8:ℝ) (7/8)) :
    |g r - ∫ s in Ioo (0:ℝ) 1, g s| ≤ 8 * ∫ s in Ioo (0:ℝ) 1, weight s * |p s| := by
  have h0 : r ∈ Icc (0:ℝ) 1 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hg : IntegrableOn g (Ioo 0 1) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have aux (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (h : ∀ x ∈ Ioo a b, |x-c| ≤ 8 * weight x) :
      |(b-c)*g b - (a-c)*g a - ∫ x in Ioo a b, g x| ≤
        8 * ∫ x in Ioo a b, weight x * |p x| := by
    have sub := Ioo_subset_Ioo ha hb
    have hc' := hc.mono (Icc_subset_Icc ha hb)
    have hp' : IntegrableOn (fun x => (x-c) * p x) (Ioo a b) := by
      refine (Integrable.const_mul (hi.mono_set sub) 8).mono'
        (((continuous_id.sub continuous_const).continuousOn.mul
          (hpc.mono sub)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)
    have hder (x) (hx : x ∈ Ioo a b) : HasDerivAt (fun t => (t-c)*g t)
        (g x + (x-c)*p x) x := by
      simpa [Pi.mul_def] using (((hasDerivAt_id' x).sub_const c).mul (hd x (sub hx)))
    have he := ftc (g := fun t => (t-c)*g t) hab ((continuous_id.sub continuous_const).continuousOn.mul hc') hder
      ((hg.mono_set sub).add hp')
    rw [integral_add (hg.mono_set sub) hp'] at he
    rw [← he, add_sub_cancel_left, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (Integrable.abs hp') (Integrable.const_mul (hi.mono_set sub) 8) measurableSet_Ioo ?_)
    intro x hx
    rw [abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)
  have hl := aux 0 r 0 le_rfl h0.1 h0.2 (fun x hx => by
    rw [sub_zero, abs_of_pos hx.1, weight, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
    exact le_min (by linarith [hx.1]) (by linarith [hx.2,hr.2]))
  have hu := aux r 1 1 h0.1 h0.2 le_rfl (fun x hx => by
    rw [abs_of_neg (sub_neg.mpr hx.2), weight, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
    exact le_min (by linarith [hx.1,hr.1]) (by linarith [hx.2]))
  rw [← adjacent h0 hg, ← adjacent h0 hi, abs_le]
  rw [abs_le] at hl hu
  constructor <;> linarith only [hl.1,hl.2,hu.1,hu.2]


theorem monotone_quad {g p : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (p x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < p x) : StrictMonoOn g (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  rw [interior_Icc]
  intro x hx
  rw [(hd x hx).deriv]
  exact hp x hx

/-- Quantile properties obtained below from individual conditional densities. -/
structure Path where
  q : ℝ → ℝ
  p : ℝ → ℝ
  cont : ContinuousOn q (Icc 0 1)
  deriv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt q (p s) s
  pos : ∀ s ∈ Ioo (0:ℝ) 1, 0 < p s
  pc : ContinuousOn p (Ioo 0 1)
  tail : ∀ s ∈ Ioo (0:ℝ) 1, weight s * p s ≤ 2
  flat : ∀ s ∈ Icc (1/8:ℝ) (7/8), |q s - (2*s-1)| ≤ 1/16 ∧ p s ≤ 4

def segment (a b : Path) (s : ℝ) := (a.q s + b.q s)/2
def speed (a b : Path) (s : ℝ) := (a.p s + b.p s)/2

theorem segment_cont (a b : Path) : ContinuousOn (segment a b) (Icc 0 1) :=
  (a.cont.add b.cont).div_const _

theorem segment_deriv (a b : Path) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (segment a b) (speed a b s) s :=
  ((a.deriv s hs).add (b.deriv s hs)).div_const _

theorem speed_pos (a b : Path) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < speed a b s := half_pos (add_pos (a.pos _ hs) (b.pos _ hs))

theorem segment_mono (a b : Path) : StrictMonoOn (segment a b) (Icc 0 1) :=
  monotone_quad (segment_cont _ _) (segment_deriv _ _) (speed_pos _ _)

theorem weight_nonneg {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ weight s :=
  le_min hs.1.le (sub_nonneg.mpr hs.2.le)

theorem variation (a b : Path) {e : ℝ → ℝ} (he : IntegrableOn e (Ioo 0 1))
    (hl : ∀ s ∈ Ioo (0:ℝ) 1, (weight s * |a.p s - b.p s|)^2/32 ≤ e s)
    {r : ℝ} (hr : r ∈ Icc (1/8:ℝ) (7/8)) :
    ((a.q r - b.q r) - ((∫ s in Ioo (0:ℝ) 1, a.q s) -
      ∫ s in Ioo (0:ℝ) 1, b.q s))^2 ≤ 2048 * ∫ s in Ioo (0:ℝ) 1, e s := by
  let g := fun s => weight s * |a.p s - b.p s|
  have hg : IntegrableOn g (Ioo 0 1) := by
    have hc : Continuous weight := by unfold weight; fun_prop
    refine (show Integrable _ _ from int_const (a := 0) (b := 1) 4).mono'
      ((hc.continuousOn.mul (a.pc.sub b.pc).abs).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hw := weight_nonneg hs
    dsimp only [g]
    rw [Real.norm_of_nonneg (mul_nonneg hw (abs_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hw).trans ?_
    rw [abs_of_pos (a.pos _ hs), abs_of_pos (b.pos _ hs)]
    linarith only [a.tail s hs,b.tail s hs]
  have ho := oscillation (g := fun s => a.q s - b.q s) (p := fun s => a.p s - b.p s)
    (a.cont.sub b.cont) (fun s hs => (a.deriv s hs).sub (b.deriv s hs)) (a.pc.sub b.pc) hg hr
  rw [integral_sub (a.cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (b.cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)] at ho
  have h := pow_le_pow_left₀ (abs_nonneg _) ho 2
  rw [sq_abs,mul_pow] at h
  have ht := weighted_L1 he hg (fun s hs => by unfold g; linarith only [hl s hs])
  unfold g at ht
  linarith only [h,ht]

end Diagonal.CompactTests

