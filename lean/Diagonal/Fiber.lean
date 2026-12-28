-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Slope
public import Diagonal.VarianceIntegral
public import Diagonal.SectionDepth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
variable {q : ℝ → ℝ} {r d e K : ℝ}

theorem anchor_inner (hr : 0 < r) (he : 0 < e) (hd : 0 ≤ d) (hs : 4*d ≤ r/2)
    (hn : ∀ x, q x ≤ 1) (hi : IntegrableOn (fun x => 1 - q x) (core r))
    (hd' : (∫ w in core r, 1 - q w) = d) :
    ∃ a, r - 4*(2*(e+d)) ≤ a ∧ a ≤ r ∧ 3/4 ≤ q a := by
  let l := min r (8 * (e+d))
  have hl : 4*d < l := lt_min (by linarith) (by linarith)
  have ha : 0 < l := by linarith
  have hs' : Icc (r-l) r ⊆ core r :=
    Icc_subset_Icc (by linarith [show l ≤ r from min_le_left _ _]) le_rfl
  by_contra! h
  have ht : l / 4 ≤ d := by
    calc
      _ = ∫ _x : ℝ in Icc (r-l) r, (1/4:ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      _ ≤ ∫ x in Icc (r-l) r, 1 - q x := by
        apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          (hi.mono_set hs') measurableSet_Icc
        intro x hx
        have : l ≤ 8*(e+d) := min_le_right _ _
        linarith [h x (by linarith [hx.1]) hx.2]
      _ ≤ _ := (setIntegral_mono_set hi (ae_of_all _ fun x => sub_nonneg.mpr (hn x))
        (Eventually.of_forall hs')).trans_eq hd'
  linarith

theorem anchor_outer (he : 0 < e) (hd : 0 ≤ d)
    (hn : ∀ x, 0 ≤ q x) (hi : Integrable q)
    (he' : (∫ w in (core r)ᶜ, q w) = e) :
    ∃ b, r < b ∧ b ≤ r + 4*(2*(e+d)) ∧ q b ≤ 1/4 := by
  let b := r + (e+d)
  let c := r + 8*(e+d)
  have hs : Icc b c ⊆ (core r)ᶜ := by
    intro x hx hx'
    have : b ≤ x := hx.1
    linarith [show x ≤ r from hx'.2]
  by_contra! h
  have ht : (c-b)/4 ≤ e := by
    calc
      _ = ∫ _x : ℝ in Icc b c, (1/4:ℝ) := by
        have hbc : b ≤ c := by unfold b c; linarith
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hbc]
        ring
      _ ≤ ∫ x in Icc b c, q x := by
        apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          hi.integrableOn measurableSet_Icc
        intro x hx
        have hx' := hx.1
        have hx'' := hx.2
        unfold b at hx'
        unfold c at hx''
        exact (h x (by linarith) (by linarith)).le
      _ ≤ _ := (setIntegral_mono_set hi.integrableOn (ae_of_all _ hn)
        (Eventually.of_forall hs)).trans_eq he'
  unfold b c at ht
  linarith

theorem fiber_one_side (hr : 0 < r) (he : 0 < e) (hd : 0 ≤ d) (hs : 4*d ≤ r/2)
    (hn : ∀ x, 0 ≤ q x) (hu : ∀ x, q x ≤ 1)
    (hc : ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)))
    (hi : Integrable q) (hd' : (∫ x in core r, 1 - q x) = d)
    (he' : (∫ x in (core r)ᶜ, q x) = e) (t : ℝ) :
    q (r+t) ≤ 3 * Real.exp (-(Real.log 3 / 8) * t / (2*(e+d))) := by
  have hm : IntegrableOn (fun x => 1 - q x) (core r) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).sub hi.integrableOn
  obtain ⟨a,ha,ha',hqa⟩ := anchor_inner hr he hd hs hu hm hd'
  obtain ⟨b,hb,hb',hqb⟩ := anchor_outer he hd hn hi he'
  exact Fiber.strip_secant hn hc hu (by positivity) ha ha' hb hb' hqa hqb

theorem reflect_interval (r : ℝ) (q : ℝ → ℝ) :
    (∫ x in core r, q (-x)) = ∫ x in core r, q x := by
  have he : (fun x : ℝ => (core r).indicator q (-x)) =
      (core r).indicator (fun x => q (-x)) := by
    ext x
    have h : -x ∈ core r ↔ x ∈ core r := by
      simp only [core, mem_Icc]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ core r <;> simp [h,hx]
  rw [← integral_indicator (show MeasurableSet (core r) from measurableSet_Icc), ← he,
    integral_neg_eq_self, integral_indicator (show MeasurableSet (core r) from measurableSet_Icc)]

theorem fiber_moment (hr : 0 < r) (hk : 0 ≤ K)
    (hd : 0 ≤ d) (hs : 4*d ≤ r/2) (hb : e+d ≤ K*r)
    (hn : ∀ x, 0 ≤ q x) (hu : ∀ x, q x ≤ 1)
    (hc : ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)))
    (hi : Integrable q) (hd' : (∫ x in core r, 1 - q x) = d)
    (he' : (∫ x in (core r)ᶜ, q x) = e) :
    (∫ w in {w | r < |w|}, (w ^ 2 - r ^ 2) * q w) ≤
      4 * VarianceIntegral.secantConstant (2*K) * r * (e+d) ^ 2 := by
  have he : 0 ≤ e := (integral_nonneg hn).trans_eq he'
  rcases he.eq_or_lt with h0 | he
  · have hnull := (integral_eq_zero_iff_of_nonneg hn
      (hi.integrableOn (s := (core r)ᶜ))).mp (he'.trans h0.symm)
    have hset : {w | r < |w|} = (core r)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, core, mem_Icc, ← abs_le, not_le]
    rw [hset, integral_congr_ae (g := fun _ => 0) (hnull.mono fun x hx => by
      simp only [hx, Pi.zero_apply, mul_zero]), integral_zero]
    have := VarianceIntegral.secantConstant_pos (show 0 ≤ 2*K by positivity)
    positivity
  have hi' : Integrable (fun x => q (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hi
  have hneg : ConcaveOn ℝ {x | 0 < q (-x)} (fun x => Real.log (q (-x))) := by
    refine ⟨?_,?_⟩
    · intro x hx y hy a b ha hb hab
      change 0 < q (-(a • x + b • y))
      rw [neg_add, ← smul_neg, ← smul_neg]
      exact hc.1 hx hy ha hb hab
    · intro x hx y hy a b ha hb hab
      simp only [neg_add, ← smul_neg]
      exact hc.2 hx hy ha hb hab
  have he'' : (∫ x in (core r)ᶜ, q (-x)) = e := by
    have hmeas : MeasurableSet (core r) := measurableSet_Icc
    have h1 := integral_add_compl hmeas hi
    have h2 := integral_add_compl hmeas hi'
    have hvol : (∫ x : ℝ, q (-x)) = ∫ x, q x := integral_neg_eq_self q volume
    rw [reflect_interval, hvol] at h2
    linarith
  have hj := VarianceIntegral.strip_secant_integral
    (show 0 < 2*(e+d) by positivity) (show 2*(e+d) ≤ 2*K*r by linarith)
    hr hn hi (fun t _ => fiber_one_side hr he hd hs hn hu hc hi hd' he' t)
    (fun t _ => by
      rw [show -r-t = -(r+t) by ring]
      exact fiber_one_side (q := fun x => q (-x)) hr he hd hs (fun x => hn (-x))
        (fun x => hu (-x)) hneg hi' ((reflect_interval r (fun x => 1-q x)).trans hd') he'' t)
  exact hj.trans_eq (by ring)

end PeakProof
end Diagonal
