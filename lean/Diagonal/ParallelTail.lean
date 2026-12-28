-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

/-! A uniform fourth moment. Each individual projection has bounded support,
so backward induction for the tail integral needs no limiting interchange. -/

variable {P : Prob} {U : Plane → ℝ}

def H (U : Plane → ℝ) (a : ℝ) := {x | a < U x}
def tail (P : Prob) (U : Plane → ℝ) (a : ℝ) :=
  ∫ x, (H U a).indicator (fun y => U y ^ 4) x ∂M P

lemma hm (hu : Continuous U) (a : ℝ) : MeasurableSet (H U a) :=
  measurableSet_lt measurable_const hu.measurable

lemma cheb (hi : Integrable (fun x => U x ^ 2) (M P))
    (hv : (∫ x, U x ^ 2 ∂M P) = 1) (a : ℝ) (A : Set Plane) (hA : MeasurableSet A)
    (hx : ∀ x ∈ A, a ≤ |U x|) (ha : 0 ≤ a) : a^2 * (M P).real A ≤ 1 := by
  have h := integral_mono ((integrable_const (μ := M P) (a^2)).indicator hA) hi (by
    intro x
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]
      simpa only [sq_abs] using pow_le_pow_left₀ ha (hx x h) 2
    rw [indicator_of_notMem h]; exact sq_nonneg _)
  rw [hv,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

lemma decay (hp : Chords P) (hu : Continuous U)
    (hl : ∀ x y : Plane, ∀ a b : ℝ, U (a • x + b • y) = a*U x+b*U y)
    (hi : Integrable (fun x => U x ^ 2) (M P))
    (hv : (∫ x, U x ^ 2 ∂M P) = 1) {a : ℝ} (ha : 40 ≤ a) :
    (M P).real (H U (3*a)) ≤ (M P).real (H U a) / 500 := by
  have hn : 0 ≤ (M P).real (H U a) := measureReal_nonneg
  have ht : (M P).real (H U a) ≤ 1/1000 := by
    have h := cheb hi hv 40 _ (hm hu a)
      (fun x hx => ha.trans ((le_of_lt hx).trans (le_abs_self _))) (by norm_num)
    linarith
  have hb : 1/2 ≤ (M P).real (H U (-a)) := by
    have h := cheb hi hv 40 _ (hm hu (-a)).compl (fun x hx => by
      change ¬ -a < U x at hx
      linarith [neg_le_abs (U x)]) (by norm_num)
    rw [probReal_compl_eq_one_sub (hm hu _)] at h
    linarith
  by_cases hx : 0 < (M P).real (H U (3*a))
  · have hc (t : ℝ) : Convex ℝ (H U t) := by
      intro x hx y hy r s hr hs hrs
      change t < U _
      rw [hl]
      exact (convex_Ioi t) hx hy hr hs hrs
    have hg := hp _ _ _ (hm hu (-a)) (hm hu (3*a)) (hm hu a) (hc _) (hc _) (hc _)
      (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
      (by
        intro x hx y hy
        change a < U _
        rw [hl]
        change -a < U x at hx
        change 3*a < U y at hy
        linarith) (by linarith) hx
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le hg 2
    rw [sq, ← Real.exp_add, show ∀ x y : ℝ, 1/2*x+1/2*y+(1/2*x+1/2*y) = x+y by
      intros; ring, Real.exp_add,Real.exp_log (by linarith),Real.exp_log hx] at hh
    nlinarith [mul_le_mul_of_nonneg_right hb hx.le,mul_le_mul_of_nonneg_right ht hn]
  linarith

lemma fourth_tail (hp : Chords P) (hu : Continuous U)
    (hl : ∀ x y : Plane, ∀ a b : ℝ, U (a • x + b • y) = a*U x+b*U y)
    (hi : Integrable (fun x => U x ^ 2) (M P))
    (hv : (∫ x, U x ^ 2 ∂M P) = 1)
    (h4 : Integrable (fun x => U x ^ 4) (M P))
    (hR : ∃ R : ℝ, ∀ᵐ x ∂M P, U x ≤ R) :
    tail P U 40 ≤ 162 * 40^4 := by
  obtain ⟨R,hR⟩ := hR
  obtain ⟨m,hm'⟩ := exists_nat_gt R
  suffices ∀ k : ℕ, ∀ a : ℝ, 40 ≤ a → R ≤ a + k →
      tail P U a ≤ 162 * a^4 * (M P).real (H U a) by
    exact (this m 40 le_rfl (by linarith)).trans
      (mul_le_of_le_one_right (by norm_num) (by simp))
  intro k
  induction k with
  | zero =>
    intro a _ ha
    have hzero : tail P U a = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hR] with x hx
      exact indicator_of_notMem (show x ∉ H U a by
        change ¬ a < U x
        simp only [Nat.cast_zero] at ha
        linarith) _
    rw [hzero]
    positivity
  | succ k ih =>
    intro a ha hb
    rw [Nat.cast_succ] at hb
    have hI := ih (3*a) (by linarith) (by linarith)
    have hs := decay hp hu hl hi hv ha
    have h₁ := (integrable_const (μ := M P) ((3*a)^4)).indicator (hm hu a)
    have h₂ := h4.indicator (hm hu (3*a))
    have step := integral_mono (h4.indicator (hm hu a)) (h₁.add h₂) (by
      intro x
      simp only [Pi.add_apply,H,indicator,mem_ofPred_eq]
      by_cases h : a < U x
      · by_cases h' : 3*a < U x
        · simp [h,h']; positivity
        simp [h,h']
        exact pow_le_pow_left₀ (by linarith) (le_of_not_gt h') 4
      by_cases h' : 3*a < U x <;> simp [h,h']; positivity)
    simp only [Pi.add_apply] at step
    rw [integral_add h₁ h₂,integral_indicator (f := fun _ => (3*a)^4) (hm hu a),setIntegral_const,smul_eq_mul] at step
    unfold tail at *
    have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ a^4 by positivity)
    have hm₁ := mul_nonneg (show 0 ≤ a^4 by positivity)
      (show 0 ≤ (M P).real (H U a) from measureReal_nonneg)
    linarith only [hI,ht,hm₁,step]


lemma Data.fourth (d : Data) : (∫ x, x.1 ^ 4 ∂M d.prob) ≤ 325 * 40^4 := by
  obtain ⟨R,hR⟩ := d.bounded
  have hi : Integrable (fun x => x.1 ^ 4) (M d.prob) := d.test (by fun_prop)
  have hl : tail d.prob Prod.fst 40 ≤ 162 * 40^4 :=
    fourth_tail d.chords continuous_fst (by intros; rfl) (d.test (by fun_prop)) d.variance hi
      ⟨R,hR.mono (fun x hx => (le_abs_self _).trans hx.1)⟩
  let v : Plane → ℝ := fun x => -x.1
  have hc : Continuous v := continuous_fst.neg
  have hv : (∫ x, v x ^ 2 ∂M d.prob) = 1 := by simpa [v] using d.variance
  have hu : tail d.prob v 40 ≤ 162 * 40^4 :=
    fourth_tail d.chords hc (by
      intro x y a b
      change -(a*x.1+b*y.1) = a*(-x.1)+b*(-y.1)
      ring) (d.test (hc.pow 2)) hv (d.test (hc.pow 4))
      ⟨R,hR.mono (fun x hx => (neg_le_abs _).trans hx.1)⟩
  have h₁ := hi.indicator (hm continuous_fst 40)
  have h₂ := (d.test (h := fun x => v x ^ 4) (hc.pow 4)).indicator (hm hc 40)
  have h₀ := integrable_const (μ := M d.prob) ((40:ℝ)^4)
  have h := integral_mono hi ((h₀.add h₁).add h₂) (by
    intro x
    simp only [Pi.add_apply,H,indicator,mem_ofPred_eq,v,show (-x.1)^4 = x.1^4 by ring]
    by_cases h : 40 < x.1 <;> by_cases h' : 40 < -x.1 <;> simp only [h,h',↓reduceIte]
    all_goals try linarith [show 0 ≤ x.1^4 by positivity]
    have ha : |x.1| ≤ 40 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 4
    rw [show |x.1|^4 = x.1^4 by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_abs,← pow_mul]] at hb
    linarith
    )
  simp only [Pi.add_apply] at h
  rw [integral_add (by exact h₀.add h₁) h₂,integral_add h₀ h₁,integral_const,probReal_univ,
    one_smul] at h
  unfold tail at hl hu
  linarith only [hl,hu,h]

theorem compact (D : ℕ → Data) : ∃ P : Prob, ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun i => (D (k i)).prob) atTop (𝓝 P) := by
  let p := fun n => (D n).prob
  have ht : IsTightMeasureSet {x | ∃ μ ∈ range p, M μ = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hh : ε = ∞
    · exact ⟨∅,isCompact_empty,fun _ _ => by simp [hh]⟩
    have he := ENNReal.toReal_pos hε.ne' hh
    let R := 1 + 1 / ε.toReal
    have hr : 0 < R := by unfold R; positivity
    let K : Set Plane := Icc (-R) R ×ˢ Icc (-1) 1
    have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
    refine ⟨K,hk,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    let d := D n
    have hi : Integrable (fun x => x.1 ^ 2) (M d.prob) := d.test (by fun_prop)
    obtain ⟨_,hb⟩ := d.bounded
    have h := integral_mono_ae
      ((integrable_const (μ := M d.prob) R).indicator hk.measurableSet.compl) hi (by
        filter_upwards [hb] with x hx
        by_cases hx' : x ∈ K
        · rw [indicator_of_notMem (notMem_compl_iff.mpr hx')]; exact sq_nonneg _
        rw [indicator_of_mem (mem_compl hx')]
        have hl : R < |x.1| := lt_of_not_ge (fun hu => hx' ⟨abs_le.mp hu,abs_le.mp hx.2⟩)
        have : 1 ≤ R := le_add_of_nonneg_right (by positivity)
        nlinarith [sq_abs x.1])
    rw [integral_indicator hk.measurableSet.compl,setIntegral_const,smul_eq_mul,d.variance] at h
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hh).mp
    change (M d.prob).real Kᶜ ≤ ε.toReal
    apply le_of_mul_le_mul_right _ hr
    apply h.trans
    unfold R
    rw [mul_add,mul_one,mul_one_div_cancel he.ne']
    linarith
  have hc := isCompact_closure_of_isTightMeasureSet (S := range p) ht
  obtain ⟨P,_,k,hk,h⟩ := hc.tendsto_subseq (x := p) (fun n => subset_closure (mem_range_self n))
  exact ⟨P,k,hk,h⟩

end Diagonal.Parallel
