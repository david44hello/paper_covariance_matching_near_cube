-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Data
variable (d : Data)
lemma spos : 0 < d.s := d.pos
lemma upos : 0 < d.u := dev_pos d.law d.i
lemma vpos : 0 < d.v := dev_pos d.law d.j
lemma glow : 9/10 ≤ d.g := d.high
lemma ghigh : d.g ≤ 1 := (gamma_bounds d.law _ _).2
lemma angle_sq : d.s^2 = (1-d.g)*(1+d.g) := by
  unfold s angle
  rw [Real.sq_sqrt (by nlinarith [gamma_bounds d.law d.i d.j])]
  unfold g
  ring
lemma small : d.s ≤ 9/20 := by
  nlinarith [d.angle_sq,d.glow]
lemma slope_abs : |d.slope| = d.g * d.u / d.v := by
  have he : cov d.f d.j d.j = d.v^2 := (dev_sq d.law _).symm
  have hu := d.upos
  have hv := d.vpos
  rw [slope,abs_div,abs_of_pos (coord_pos d.law _),he]
  change _ = |cov d.f d.i d.j| / (d.u*d.v) * d.u / d.v
  field_simp
lemma nonneg : 0 ≤ Z d.f := by
  have h := scalar_sum OneDim.scalar d.law d.cube
  nlinarith [sq_nonneg (meanNorm d.f)]
lemma deficit (k) : 0 ≤ 1 - 3 * cov d.f k k ∧ 1 - 3 * cov d.f k k ≤ Z d.f := by
  have h (i) : 0 ≤ 1 - 3 * cov d.f i i := by
    nlinarith [OneDim.scalar d.f d.law d.cube i, sq_nonneg (mean d.f i)]
  refine ⟨h k,?_⟩
  have hs := Finset.single_le_sum (f := fun i => 1 - 3 * cov d.f i i)
    (fun i _ => h i) (Finset.mem_univ k)
  simpa [Finset.sum_sub_distrib,← Finset.mul_sum,Z,Matrix.trace] using hs
lemma mean_small (i) : |mean d.f i| ≤ Real.sqrt (Z d.f) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((by simpa using OneDim.scalar d.f d.law d.cube i :
    mean d.f i ^ 2 ≤ 1 - 3 * cov d.f i i).trans (d.deficit i).2)
lemma zi_small (i) : zi 4 d.f i ≤ 2 * Z d.f := by
  unfold zi
  linarith only [OneDim.scalar d.f d.law d.cube i,(d.deficit i).2]
lemma expn (hz : 2 * Z d.f ≤ 1/10^16) :
    Nonempty (Expansion (marginal d.f d.j) 400000000 (zi 4 d.f d.j)) := by
  obtain ⟨_,hs⟩ := marginal_support (by norm_num : (4:ℝ) ≤ 4) d.law d.cube d.j
    ((d.zi_small d.j).trans hz)
  exact hs.expansion

lemma upper {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hz : 2 * Z d.f ≤ 1/10^16)
    (hh : 400000000*(2 * Z d.f) ≤ (σ/16)^2) :
    ∀ᵐ t : ℝ, marginal d.f d.j t ≤ (1+σ)*line t := by
  obtain ⟨E⟩ := d.expn hz
  filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with t ht ht'
  by_cases hx : |t| ≤ 1
  · have h : |t| < 1 := abs_lt.mpr
      ⟨lt_of_le_of_ne (abs_le.mp hx).1 ht'.symm,lt_of_le_of_ne (abs_le.mp hx).2 ht⟩
    have ha := (abs_le.mp (E.exp_close hσ hσ' (by linarith only [hh,d.zi_small d.j]) h)).2
    rw [line,ite_eq_left hx]
    linarith only [E.formula _ h,ha,hσ,
      mul_nonneg (Real.exp_pos (E.h+E.slope*t)).le (E.bounds _ h).1]
  have hh' := marginal_line d.cube d.j t
  simp [line,hx] at hh' ⊢
  linarith

end Data

/-- Sequences witnessing unbounded angle to deficit ratio. -/
structure Failure (D : ℕ → Data) : Prop where
  small : Tendsto (fun n => Z (D n).f / (D n).s) atTop (𝓝 0)

namespace Failure
variable {D : ℕ → Data} (h : Failure D)
include h
lemma subseq {k : ℕ → ℕ} (hk : StrictMono k) : Failure (fun i => D (k i)) :=
  ⟨h.small.comp hk.tendsto_atTop⟩

lemma trace : Tendsto (fun n => Z (D n).f) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (D n).nonneg) (fun n => ?_) h.small
  apply (le_div_iff₀ (D n).spos).mpr
  exact mul_le_of_le_one_right (D n).nonneg (by linarith [(D n).small])

lemma core {σ c : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ t, |t| ≤ 1 - c*(D n).s → 1-σ ≤ 2*marginal (D n).f (D n).j t := by
  let K : ℝ := 4*400000000/σ
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [h.small.eventually (gt_mem_nhds (show 0 < c/(2*K) by positivity)),
    h.trace.eventually (gt_mem_nhds (show (0:ℝ) < 1/10^16/2 by norm_num)),
    h.trace.eventually (gt_mem_nhds (show 0 < (σ/16)^2/800000000 by positivity))]
    with n hr hz ht
  obtain ⟨E⟩ := (D n).expn (by linarith)
  intro t hx
  have hr' := (div_lt_iff₀ (D n).spos).mp hr
  rw [div_mul_eq_mul_div] at hr'
  have ha := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp hr'
  apply E.core hσ hσ' (by linarith only [ht,(D n).zi_small (D n).j])
  change |t| < 1 - K * _
  linarith only [hx,ha,mul_le_mul_of_nonneg_left ((D n).zi_small (D n).j) hk.le]
end Failure

lemma project_test {n : ℕ} {f : Density (n+1)} (hf : BoxFunction f) (j : Fin (n+1))
    {q : ℝ → ℝ} (hq : Continuous q) (B : ℝ) (hb : ∀ t, |q t| ≤ B) :
    (∫ x, q (x j) * f x) = ∫ t, q t * marginal f j t := by
  have hi : Integrable (fun x => q (x j) * f x) := by
    refine (hf.int.norm.const_mul B).mono'
      ((hq.comp (continuous_apply j)).aestronglyMeasurable.mul hf.int.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  rw [integrate_split hi j]
  simp only [sectionAt,Fin.insertNth_apply_same,integral_const_mul,Affinity.marginal]

lemma test_int {q p : ℝ → ℝ} (hq : Continuous q) (B : ℝ) (hb : ∀ t, |q t| ≤ B)
    (hp : Integrable p) : Integrable (fun t => q t * p t) := by
  refine (hp.norm.const_mul B).mono'
    (hq.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

def Uniform (P : Prob) : Prop := ∀ (q : ℝ → ℝ), Continuous q → ∀ B : ℝ, (∀ x, |q x| ≤ B) →
  (∫ x, q x.2 ∂M P) = ∫ t, q t * line t

lemma uniform_limit {D : ℕ → Data} {P : Prob} (h : Failure D)
    (ht : Tendsto (fun n => (D n).prob) atTop (𝓝 P)) : Uniform P := by
  have aux (q : ℝ → ℝ) (hq : Continuous q) (B : ℝ) (hb : ∀ x, |q x| ≤ B) :
      (∫ x, q x.2 ∂M P) ≤ ∫ t, q t * line t := by
    have hu (σ : ℝ) (hs : 0 < σ) (hs' : σ ≤ 1) :
        (∫ x, q x.2 ∂M P) + B ≤ (1+σ)*((∫ t, q t * line t) + B) := by
      apply le_of_tendsto ((weak ht (g := fun x => q x.2) (hq.comp continuous_snd) B
        (fun x => hb _)).add_const B)
      filter_upwards [h.trace.eventually (gt_mem_nhds (show (0:ℝ) < 1/10^16/2 by norm_num)),
        h.trace.eventually (gt_mem_nhds (show 0 < (σ/16)^2/800000000 by positivity))]
        with n hz ha
      let d := D n
      have hh := d.upper hs hs' (by unfold d; linarith) (by unfold d; linarith)
      have hi := marginal_integrable d.law d.j
      have h₁ := test_int hq B hb hi
      have h₂ := test_int hq B hb line_integrable
      change (∫ x, q x.2 ∂M d.prob) + B ≤ _
      rw [d.eval (h := fun x => q x.2) (by fun_prop)]
      change (∫ x, q (x d.j)*d.f x) + B ≤ _
      rw [project_test d.box d.j hq B hb]
      have hh' := integral_mono_ae (h₁.add (hi.const_mul B))
        ((h₂.add (line_integrable.const_mul B)).const_mul (1+σ)) (by
          filter_upwards [hh] with t ht'
          simp only [Pi.add_apply]
          linarith only [mul_le_mul_of_nonneg_left ht'
            (show 0 ≤ q t + B by linarith [(abs_le.mp (hb t)).1])])
      simp only [Pi.add_apply] at hh'
      rw [integral_add h₁ (hi.const_mul B),integral_const_mul, marginal_mass d.law,
        integral_const_mul, integral_add h₂ (line_integrable.const_mul B),
        integral_const_mul,line_mass,mul_one] at hh'
      exact hh'
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have he := ge_of_tendsto ((t.const_add 1).mul_const ((∫ t, q t * line t)+B))
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x, q x.2 ∂M P)+B ≤ (1+r)*((∫ t, q t * line t)+B) by
        filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds zero_lt_one)]
          with r hr hr'; exact hu _ hr hr'.le)
    linarith
  intro q hq B hb
  refine le_antisymm (aux _ hq B hb) ?_
  have hh := aux (fun t => -q t) hq.neg B (by simpa using hb)
  simpa only [neg_mul,integral_neg,neg_le_neg_iff] using hh

end Diagonal.Parallel
