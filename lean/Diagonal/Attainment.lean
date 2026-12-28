-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Axis
public import Diagonal.ProfileLimit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} {b : ℝ}

/-- Two conclusions of the cap analysis in §13, on the same bodies. -/
def CapAsymptotics : Prop :=
  ∀ {a t : ℕ → ℝ} {A : Basis} {f : Family}, small a → TwoCapFamily a t A f →
    ratio (fun n => d (f n)) a ∧
    (moderate a → ratio (fun n => G (f n)) (fun n => 4/5 * entropyScale (a n)))

/-- The zero-regime row comparison before conditional Jensen. The vector
is the sum of the off-diagonal rows in the signed coordinate system. -/
def ZeroRows : Prop :=
  ∀ {t : ℕ → ℝ} {A : Basis} {f : Family},
    TwoCapFamily (CapScale.rate 0) t A f → Regime f 0 →
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ O : Frame n, Matched (f n) O →
        (∫ x in (O '' Q n)ᶜ, f n x) ≤ 2 * dimensionless f n →
        ∃ w : V n, dimensionless f n * (1-z n) ≤ |axis n ⬝ᵥ w| ∧
          absoluteProjection w / 2 - z n * dimensionless f n ≤
            ∫ x in (O '' Q n)ᶜ, f n x

def AxisLimit := Tendsto (fun n => absoluteProjection (axis n)) atTop (𝓝 (2 * bound 0))

theorem zero_lower (hrow : ZeroRows) (hclt : AxisLimit)
    (h : TwoCapFamily (CapScale.rate 0) t A f) (hf : Regime f 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, bound 0 - ε ≤ leastEscape f 0 n := by
  intro ε hε
  obtain ⟨z,hz,hw⟩ := hrow h hf
  have hlim : Tendsto (fun n => (1-z n) * absoluteProjection (axis n) / 2 - z n)
      atTop (𝓝 (bound 0)) := by
    unfold AxisLimit at hclt
    simpa using (((hz.const_sub 1).mul hclt).div_const 2).sub hz
  have hb : bound 0 ≤ 2 := by
    have hsq : 1 ≤ Real.sqrt (6 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    simp only [bound, ite_true]
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hw, hf.1, positive_scale hf, eventually_gt_atTop 0,
    hlim.eventually_const_lt (sub_lt_self _ hε)] with n hn hl hp hn0 hval
  have hpos : 0 ≤ absoluteProjection (axis n) :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) ((cube_isLaw n).nonneg x)
  simp only [leastEscape,cost,ite_true]
  rw [le_div_iff₀ hp]
  let := hl.1.hasMatch
  apply le_ciInf
  intro O
  rcases le_total (∫ x in (O.val '' Q n)ᶜ, f n x) (2 * dimensionless f n) with hc | hc
  · obtain ⟨w, hw₁, hw₂⟩ := hn O.val O.property hc
    have h1 := (mul_le_mul_of_nonneg_right hw₁ hpos).trans (projection_lower hn0 w)
    linarith only [h1, hw₂, mul_le_mul_of_nonneg_right hval.le hp.le]
  · exact (mul_le_mul_of_nonneg_right (by linarith : bound 0 - ε ≤ 2) hp.le).trans hc

theorem cap_rate (hcap : CapAsymptotics) (hb : 0 ≤ b)
    (h : TwoCapFamily (CapScale.rate b) t A f) :
    Regime f b ∧ UniformSymmetric f ∧ Tendsto (price f) atTop (𝓝 (4/5)) := by
  obtain ⟨hs,hm,_⟩ := CapScale.rate_spec hb
  obtain ⟨hd,hg⟩ := hcap hs h
  obtain ⟨hd',_,hscale,he⟩ := CapScale.rate_transfer hb hd
  refine ⟨⟨?_,hd'.2,hscale⟩, (cap_law h).1, ?_⟩
  · filter_upwards [cap_symmetry h,hd'.1] with n hn hdn
    exact ⟨hn.1,hn.2.1,hdn.1⟩
  have hr := hg hm
  unfold ratio at hr he
  have hp := (hr.div he one_ne_zero).const_mul (4/5 : ℝ)
  rw [div_one, mul_one] at hp
  refine hp.congr' ?_
  filter_upwards [hs.1,hd'.1] with n h1 h2
  have ha : 0 < entropyScale (CapScale.rate b n) :=
    mul_pos h1.1 (Real.log_pos (one_lt_one_div h1.1 h1.2))
  have hd0 : 0 < entropyScale (d (f n)) :=
    mul_pos h2.1 (Real.log_pos (one_lt_one_div h2.1 h2.2))
  simp only [price, Pi.div_apply]
  field_simp

theorem sharp_examples (hcap : CapAsymptotics) (h14 : OverlapClaim)
    (hz : SmallCrossings) (hrow : ZeroRows) (hclt : AxisLimit) (hb : initial b) :
    ∃ f : Family, UniformSymmetric f ∧ Regime f b ∧ attains b (distance f b) ∧
      attains b (leastEscape f b) ∧ Tendsto (price f) atTop (𝓝 (4/5)) := by
  have hb' : 0 ≤ b := hb.elim (fun h => h.ge) (fun h => h.1.le)
  obtain ⟨hs,_,hl⟩ := CapScale.rate_spec hb'
  obtain ⟨t,A,f,hf⟩ := make_family hs
  obtain ⟨hr,hu,hp⟩ := cap_rate hcap hb' hf
  refine ⟨f,hu,hr,?_,?_,hp⟩
  · rcases hb with rfl | h
    · exact (attainment_of_lower (zero_upper hz hr) (escape_le hr) (zero_lower hrow hclt hf hr)).1
    · have hd := (h14 _ t A f b hs h.1 hl hf).2.1
      unfold attains distance cost bound
      simpa only [ite_eq_right h.1.ne', sub_sub_cancel] using hd.const_sub 1
  · rcases hb with rfl | h
    · exact (attainment_of_lower (zero_upper hz hr) (escape_le hr) (zero_lower hrow hclt hf hr)).2
    · have ht := (h14 _ t A f b hs h.1 hl hf).1
      unfold attains leastEscape cost bound
      simp only [ite_eq_right h.1.ne']
      refine (ht.const_sub 1).congr' ?_
      filter_upwards [cap_symmetry hf] with n hn
      rw [survival_escape hn.1 hn.2.2,sub_sub_cancel]

/-- Theorem 15.1. In the positive range the block formula reduces the
upper bound to the weighted Gaussian estimate. At zero the scale must be
kept inside the comparison. -/
theorem profile (h16 : Envelope.EnvelopeClaim)
    (hrow : ∀ b, 0 < b → mStar 0 / 3 ≤ mStar (b/(2*Real.sqrt 3)) →
      GaussianRows.rowComparison b)
    (hz : SmallCrossings) (hcap : CapAsymptotics) (hzero : ZeroRows) (hclt : AxisLimit) :
    ProfileClaim := by
  intro b hb
  rcases hb with rfl | ⟨hp, hm⟩
  · constructor
    · exact fun _ hf => ⟨zero_upper hz hf, upper_escape hf (zero_upper hz hf)⟩
    obtain ⟨t,A,f,hf⟩ := make_family (CapScale.rate_spec (le_refl (0:ℝ))).1
    have hr := (cap_rate hcap le_rfl hf).1
    exact ⟨f,hr,attainment_of_lower (zero_upper hz hr) (escape_le hr) (zero_lower hzero hclt hf hr)⟩
  · obtain ⟨hlim,f,_,hr,hd,he⟩ := positive_range h16 hp hm (hrow b hp hm)
    exact ⟨hlim,f,hr,hd,he⟩

end Transition
end Diagonal
