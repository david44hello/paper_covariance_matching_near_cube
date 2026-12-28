-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearTaylor
public import Diagonal.LinearDeduction
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Choice of the active constraint. The path begins above the value
of the potential at zero. Its left endpoint need not be attained. -/

variable {f p : Density n} {a t δ : ℝ} {v : V n}

structure Path (f : Density n) (a : ℝ) (Vt : ℝ → V n) : Prop where
  centered : ∀ t, a < t → Centered (excess f (tilt t (Vt t)))
  left : Tendsto (fun t => mass (excess f (tilt t (Vt t)))) (𝓝[>] a) (𝓝 0)
  contMass : ContinuousOn (fun t => mass (excess f (tilt t (Vt t)))) (Ioi a)
  contSet : ContinuousOn (fun t => inactive f (tilt t (Vt t))) (Ioi a)

theorem Path.choose {Vt : ℝ → V n} (hp : Path f a Vt) (hz : 0 < Z f)
    (ha : a < t) (hm : Z f ≤ mass (excess f (tilt t (Vt t))))
    (hs : inactive f (tilt t (Vt t)) ≤ δ) :
    ∃ s ∈ Ioc a t, Choice δ f s (Vt s) := by
  let M := fun s => mass (excess f (tilt s (Vt s)))
  let I := fun s => inactive f (tilt s (Vt s))
  let g := fun s => min (M s - Z f) (δ - I s)
  have he : ∀ᶠ x in 𝓝[>] a, M x < Z f := hp.left.eventually (gt_mem_nhds hz)
  obtain ⟨b, hb, hb', hb''⟩ := (he.and ((eventually_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)))).exists
  have hc : ContinuousOn g (Icc b t) := by
    have h1 : ContinuousOn M (Ioi a) := hp.contMass
    have h2 : ContinuousOn I (Ioi a) := hp.contSet
    have h3 : ContinuousOn g (Ioi a) := by unfold g; fun_prop
    exact h3.mono (fun _ hx => lt_of_lt_of_le hb' hx.1)
  have hle : g b ≤ 0 := (min_le_left _ _).trans (sub_nonpos.mpr hb.le)
  have hge : 0 ≤ g t := le_min (sub_nonneg.mpr hm) (sub_nonneg.mpr hs)
  obtain ⟨s, hs', hg⟩ := intermediate_value_Icc hb''.le hc (show (0:ℝ) ∈ Icc (g b) (g t)
    from ⟨hle,hge⟩)
  have hsa : a < s := lt_of_lt_of_le hb' hs'.1
  have hh := le_min_iff.mp (show 0 ≤ min (M s - Z f) (δ - I s) from hg.ge)
  refine ⟨s, ⟨hsa,hs'.2⟩, hp.centered s hsa, sub_nonneg.mp hh.1, sub_nonneg.mp hh.2, ?_⟩
  unfold g at hg
  rcases min_choice (M s - Z f) (δ - I s) with h|h
  · exact Or.inl (sub_eq_zero.mp (h.symm.trans hg))
  · exact Or.inr (sub_eq_zero.mp (h.symm.trans hg)).symm

lemma exp_drop (h0 : 0 ≤ t) (h1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have hh : 1 ≤ (1-t/2) * Real.exp t := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t)
      (by linarith : 0 ≤ 1-t/2)]
  rw [Real.exp_neg]
  linarith [(inv_le_iff_one_le_mul₀ (Real.exp_pos t)).mpr hh]

lemma close_tilt (h0 : 0 ≤ t) (hv : len v ≤ 1) :
    L1 (fun x => tilt t v x - Real.exp (-t) * cube n x) ≤ Real.sqrt productC * len v := by
  have he (x : V n) : |tilt t v x - Real.exp (-t) * cube n x| =
      Real.exp (-t) * |tilt 0 v x - cube n x| := by
    simp [tilt, relative, factor, Real.exp_add, mul_assoc, ← mul_sub,
      abs_mul, abs_of_pos (Real.exp_pos _)]
  unfold L1
  simp_rw [he, integral_const_mul]
  have hi := rel_close (rel_int (factor_cont 0 v))
    (rel_int (((factor_cont 0 v).sub (continuous_const (y := (1:ℝ)))).pow 2))
  have hh : (0:ℝ)^2 + dot v v ≤ 1 := by rw [← len_sq]; nlinarith [len_nonneg v]
  have hd := (product_estimate.local_bound 0 v hh).1
  have hl := len_nonneg v
  apply (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0))).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt product_pos.le, len_sq]
  simpa only [tilt, zero_pow (by decide : 2 ≠ 0), zero_add] using hi.trans hd

lemma high_point (hf : IsLaw f) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hv : len v ≤ 1) :
    t/2 * inactive f (tilt t v) ≤
      L1 (fun x => f x - cube n x) + Real.sqrt productC * len v ∧
    t/2 - Real.sqrt productC * len v ≤ mass (excess f (tilt t v)) := by
  let p := tilt t v
  let b := Real.exp (-t)
  let A := {x | f x ≤ p x}
  have hm : MeasurableSet A := measurableSet_le hf.upper.measurable (tilt_meas t v)
  have hi : Integrable p := rel_int (factor_cont t v)
  have hc := cube_isLaw n
  have hh := (hf.integrable.sub' hc.integrable).abs
  have hj := (hi.sub' (hc.integrable.const_mul b)).abs
  have h := close_tilt h0 hv
  have hb : t/2 ≤ 1 - b := exp_drop h0 h1
  constructor
  · apply le_trans _ (add_le_add_right h _)
    unfold inactive mass L1
    change t / 2 * (∫ x, A.indicator (cube n) x) ≤ _ + ∫ x, |p x - b * cube n x|
    rw [← integral_const_mul, ← integral_add hh hj]
    apply integral_mono ((hc.integrable.indicator hm).const_mul _) (hh.add hj)
    intro x
    change t/2 * A.indicator (cube n) x ≤ |f x - cube n x| + |p x - b * cube n x|
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      change f x ≤ p x at hx
      linarith [mul_le_mul_of_nonneg_right hb (hc.nonneg x), neg_le_abs (f x - cube n x),
        le_abs_self (p x - b * cube n x)]
    · rw [indicator_of_notMem hx, mul_zero]
      positivity
  · have hu : mass p - b ≤ Real.sqrt productC * len v := by
      apply le_trans _ h
      have he : (∫ x, p x - b * cube n x) = mass p - b := by
        rw [integral_sub hi (hc.integrable.const_mul _), integral_const_mul, hc.mass, mul_one]
        rfl
      exact he.ge.trans ((le_abs_self _).trans abs_integral_le_integral_abs)
    have hw : 1 - mass p ≤ mass (excess f p) := by
      have h' := integral_mono (hf.integrable.sub' hi) (excess_int hf.integrable hi)
        (fun x => le_max_left _ _)
      rw [integral_sub hf.integrable hi, hf.mass] at h'
      exact h'
    exact le_trans (by linarith) hw

end Linear
end Diagonal
