-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceOrthogonal
public import Diagonal.BoundedProjection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs
variable {n : ℕ} {f : Density n}

def retained (f : Density n) := fun x => min (f x) (cube n x)
def integrand (f : Density n) (i j : Fin n) (a b : ℝ) (z : ℝ × V n) :=
  endpointWeight (z.2 i + a*z.1) * endpointWeight (z.2 j + b*z.1) * retained f z.2
def occupancy (f : Density n) (i j : Fin n) (a b s : ℝ) :=
  ∫ x, integrand f i j a b (s,x)

theorem w_nn (x : ℝ) : 0 ≤ endpointWeight x := by unfold endpointWeight; positivity

theorem w_le (x : ℝ) : endpointWeight x ≤ 1 := by
  have h : max 0 (1-x^2) ≤ 1 := max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  unfold endpointWeight
  nlinarith [le_max_left (0:ℝ) (1-x^2)]

theorem retained_nn (hf : IsLaw f) (x) : 0 ≤ retained f x :=
  le_min (hf.nonneg x) ((cube_isLaw _).nonneg x)

theorem w_log {s t a b : ℝ} (hs : 0 < endpointWeight s) (ht : 0 < endpointWeight t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    0 < endpointWeight (a*s+b*t) ∧
    a*Real.log (endpointWeight s) + b*Real.log (endpointWeight t) ≤
      Real.log (endpointWeight (a*s+b*t)) := by
  have h (x) (hx : 0 < endpointWeight x) : 0 < 1-x^2 := by
    by_contra! h'
    simp [endpointWeight,max_eq_left h'] at hx
  have h1 := h s hs
  have h2 := h t ht
  have h3 : a*(1-s^2)+b*(1-t^2) ≤ 1-(a*s+b*t)^2 := by
    have hv := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s-t))
    linarith only [hv,hab,congrArg (fun v => v * (a*s^2+b*t^2)) hab]
  have h4 : 0 < a*(1-s^2)+b*(1-t^2) := by
    rcases ha.eq_or_lt with h|h
    · subst a
      simp only [zero_add] at hab
      subst b
      simpa using h2
    exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg hb h2.le)
  have h5 := h4.trans_le h3
  have he (x : ℝ) (hx : 0 < 1-x^2) :
      Real.log (endpointWeight x) = 2 * Real.log (1-x^2) - Real.log 4 := by
    rw [endpointWeight,max_eq_right hx.le,Real.log_div (by positivity) (by positivity),Real.log_pow]
    norm_num
  refine ⟨by rw [endpointWeight,max_eq_right h5.le]; positivity,?_⟩
  rw [he s h1,he t h2,he _ h5]
  have hc := convexOn_exp.2 (mem_univ (Real.log (1-s^2))) (mem_univ (Real.log (1-t^2))) ha hb hab
  simp only [smul_eq_mul,Real.exp_log h1,Real.exp_log h2] at hc
  have hl := Real.log_le_log (Real.exp_pos _) (hc.trans h3)
  rw [Real.log_exp] at hl
  linarith only [hl,congrArg (fun x => x*Real.log 4) hab]

theorem retained_log (hf : IsLaw f) {x y : V n} (hx : 0 < retained f x)
    (hy : 0 < retained f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    0 < retained f (a • x + b • y) ∧
      a*Real.log (retained f x) + b*Real.log (retained f y) ≤
        Real.log (retained f (a • x + b • y)) := by
  have h {g : Density n} (hg : IsLaw g) (hle : ∀ z, retained f z ≤ g z) :
      0 < g (a • x + b • y) ∧
      a*Real.log (retained f x) + b*Real.log (retained f y) ≤ Real.log (g (a • x + b • y)) :=
    ⟨hg.concave.1 (hx.trans_le (hle x)) (hy.trans_le (hle y)) ha hb hab,
      (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hx (hle x)) ha)
        (mul_le_mul_of_nonneg_left (Real.log_le_log hy (hle y)) hb)).trans
          (hg.concave.2 (hx.trans_le (hle x)) (hy.trans_le (hle y)) ha hb hab)⟩
  have h1 := h hf (fun z => min_le_left _ _)
  have h2 := h (cube_isLaw n) (fun z => min_le_right _ _)
  rcases le_total (f (a • x + b • y)) (cube n (a • x + b • y)) with h|h
  · simpa only [retained,min_eq_left h] using h1
  simpa only [retained,min_eq_right h] using h2

theorem occupancy_log (hf : IsLaw f) (i j : Fin n) (a b : ℝ) :
    ConcaveOn ℝ {s | 0 < occupancy f i j a b s} (fun s => Real.log (occupancy f i j a b s)) := by
  let F := integrand f i j a b
  let p := fun z : ℝ × V n => z.2 i + a*z.1
  let q := fun z : ℝ × V n => z.2 j + b*z.1
  have hw : Continuous endpointWeight := by unfold endpointWeight; fun_prop
  have h0 (z : ℝ × V n) : 0 ≤ F z :=
    mul_nonneg (mul_nonneg (w_nn _) (w_nn _)) (retained_nn hf _)
  have h1 (z : ℝ × V n) : F z ≤ cube n z.2 :=
    (mul_le_of_le_one_left (retained_nn hf _)
      ((mul_le_of_le_one_left (w_nn _) (w_le _)).trans (w_le _))).trans (min_le_right _ _)
  have h2 (z : ℝ × V n) (hz : 0 < F z) :
      0 < endpointWeight (p z) ∧ 0 < endpointWeight (q z) ∧ 0 < retained f z.2 := by
    have hu := pos_of_mul_pos_left hz (retained_nn hf _)
    exact ⟨pos_of_mul_pos_left hu (w_nn _),pos_of_mul_pos_right hu (w_nn _),
      pos_of_mul_pos_right hz (mul_nonneg (w_nn _) (w_nn _))⟩
  have h3 (x y) (hx : 0 < F x) (hy : 0 < F y) (r s : ℝ)
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1) :
      0 < F (r • x + s • y) ∧
      r*Real.log (F x) + s*Real.log (F y) ≤ Real.log (F (r • x + s • y)) := by
    obtain ⟨hp,hq,ht⟩ := h2 x hx
    obtain ⟨hp',hq',ht'⟩ := h2 y hy
    obtain ⟨hp0,hp1⟩ := w_log hp hp' hr hs hrs
    obtain ⟨hq0,hq1⟩ := w_log hq hq' hr hs hrs
    obtain ⟨ht0,ht1⟩ := retained_log hf ht ht' hr hs hrs
    have h4 (z : ℝ × V n) (h : 0 < endpointWeight (p z)) (h' : 0 < endpointWeight (q z))
        (h'' : 0 < retained f z.2) :
        Real.log (F z) = Real.log (endpointWeight (p z)) + Real.log (endpointWeight (q z)) +
          Real.log (retained f z.2) :=
      (Real.log_mul (mul_pos h h').ne' h''.ne').trans
        (by rw [Real.log_mul h.ne' h'.ne'])
    have hp2 : r*p x + s*p y = p (r • x + s • y) := by simp [p]; ring
    have hq2 : r*q x + s*q y = q (r • x + s • y) := by simp [q]; ring
    rw [hp2] at hp0 hp1
    rw [hq2] at hq0 hq1
    refine ⟨mul_pos (mul_pos hp0 hq0) ht0,?_⟩
    rw [h4 x hp hq ht,h4 y hp' hq' ht',h4 _ hp0 hq0 ht0]
    change _ ≤ _ + Real.log (retained f (r • x.2 + s • y.2))
    linarith only [hp1,hq1,ht1]
  have hm : Measurable F :=
    ((hw.measurable.comp (show Measurable p by unfold p; fun_prop)).mul
      (hw.measurable.comp (show Measurable q by unfold q; fun_prop))).mul
      ((hf.upper.measurable.inf (cube_isLaw _).upper.measurable).comp measurable_snd)
  obtain ⟨C,hC⟩ := (OneDim.Projection.box_of_law (cube_isLaw n) cube_off_Q).bound
  refine BoxProjection.marginal hm h0 ?_ ⟨C,fun z => (h1 z).trans (hC z.2)⟩
    ⟨fun x hx y hy r s hr hs hrs => (h3 x y hx hy r s hr hs hrs).1,
     fun x hx y hy r s hr hs hrs => (h3 x y hx hy r s hr hs hrs).2⟩
  intro t x hx
  exact le_antisymm ((h1 (t,x)).trans_eq (cube_off_Q _ hx)) (h0 _)

end Diagonal.Transition.Pairs
