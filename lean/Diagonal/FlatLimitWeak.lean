-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Parallel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

open LogConcaveEntropy278 (densityMeasure)

variable {n : ℕ} {B ρ : ℝ}

abbrev LawOn (n : ℕ) := ProbabilityMeasure (V n)
abbrev μ (P : LawOn n) := (P : Measure (V n))
def Supported (P : LawOn n) : Prop := ∀ᵐ x ∂μ P, x ∈ Q n

structure Block (n : ℕ) where
  f : Density n
  law : IsLaw f
  off : OnCube f

namespace Block
variable (d : Block n)

def prob : LawOn n := ⟨densityMeasure volume d.f, d.law.asLogLaw.law.prob⟩
lemma eval (g : V n → ℝ) : (∫ x, g x ∂μ d.prob) = ∫ x, g x * d.f x :=
  d.law.asLogLaw.law.integral g

lemma event {A : Set (V n)} (ha : MeasurableSet A) :
    (μ d.prob).real A = ∫ x in A, d.f x := by
  change (densityMeasure volume d.f).real A = _
  rw [Measure.real_def,densityMeasure,withDensity_apply _ ha,
    ← ofReal_integral_eq_lintegral_ofReal d.law.integrable.integrableOn
      (.of_forall d.law.nonneg),ENNReal.toReal_ofReal (integral_nonneg d.law.nonneg)]

lemma support : Supported d.prob := by
  apply ae_iff.mpr
  change μ d.prob (Q n)ᶜ = 0
  apply (ENNReal.toReal_eq_zero_iff _).mp _ |>.resolve_right (measure_ne_top _ _)
  rw [← Measure.real_def,d.event (Q_body _).1.measurableSet.compl]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (Q_body n).1.measurableSet.compl] with x hx
  exact d.off _ hx

lemma zpos (hB : 4 ≤ B) : 0 ≤ z B d.f := z_nonneg OneDim.scalar one_pos hB d.law d.off
lemma small (hB : 4 ≤ B) (i : Fin n) : zi B d.f i ≤ z B d.f :=
  (zi_bounds OneDim.scalar one_pos hB d.law d.off i).2

end Block

variable {P : LawOn n}

lemma Supported.int (h : Supported P) {g : V n → ℝ} (hg : Continuous g) :
    Integrable g (μ P) := by
  obtain ⟨C,hC⟩ := (Q_body n).1.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (h.mono fun _ hx => hC _ hx)

def trunc (x : ℝ) := max (-1) (min x 1)
lemma trunc_cont : Continuous trunc := by unfold trunc; fun_prop
lemma trunc_mem (x) : |trunc x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
lemma trunc_eq {x : ℝ} (h : |x| ≤ 1) : trunc x = x := by
  rw [trunc,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

structure Weak (D : ℕ → Block n) (P : LawOn n) : Prop where
  tend : Tendsto (fun m => (D m).prob) atTop (𝓝 P)
  supp : Supported P

variable {D : ℕ → Block n}

lemma Weak.tests (h : Weak D P) {g : V n → ℝ} (hg : Continuous g) :
    Tendsto (fun m => ∫ x, g x * (D m).f x) atTop (𝓝 (∫ x, g x ∂μ P)) := by
  let a := fun x : V n => fun i => trunc (x i)
  have hc : Continuous a := continuous_pi fun i => trunc_cont.comp (continuous_apply i)
  obtain ⟨C,hC⟩ := (Q_body n).1.exists_bound_of_continuousOn hg.continuousOn
  let F := BoundedContinuousFunction.ofNormedAddCommGroup (g ∘ a) (hg.comp hc) C
    (fun x => hC (a x) (fun _ => trunc_mem _))
  have he (R : LawOn n) (hr : Supported R) : (∫ x, F x ∂μ R) = ∫ x, g x ∂μ R := by
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    exact congrArg g (show a x = x from funext fun i => trunc_eq (hx i))
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tend F
  rw [he P h.supp] at hf
  exact hf.congr' (.of_forall fun m => (he _ (D m).support).trans ((D m).eval g))

lemma compact_block (D : ℕ → Block n) :
    ∃ (P : LawOn n) (k : ℕ → ℕ), StrictMono k ∧ Weak (fun m => D (k m)) P := by
  let p := fun m => (D m).prob
  have ht : IsTightMeasureSet {x | ∃ ν ∈ range p, μ ν = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Q n,(Q_body n).1,?_⟩
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
    exact le_trans (ae_iff.mp (D m).support).le bot_le
  have hc := isCompact_closure_of_isTightMeasureSet (S := range p) ht
  obtain ⟨P,_,k,hk,h⟩ := hc.tendsto_subseq (x := p) (fun m => subset_closure (mem_range_self m))
  refine ⟨P,k,hk,h,?_⟩
  have hs := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (Q_body n).1.isClosed.isOpen_compl
  have he (i : ℕ) : μ ((p ∘ k) i) (Q n)ᶜ = 0 := ae_iff.mp (D (k i)).support
  change μ P (Q n)ᶜ ≤ liminf (fun i => μ ((p ∘ k) i) (Q n)ᶜ) atTop at hs
  simp_rw [he] at hs
  apply ae_iff.mpr
  change μ P (Q n)ᶜ = 0
  simpa using hs

structure Regime (B ρ : ℝ) (D : ℕ → Block n) : Prop where
  large : 4 ≤ B
  rho : 0 < ρ
  sub : ρ < 1
  pair : ∀ m, Pair (D m).f ρ
  tend : Tendsto (fun m => z B (D m).f) atTop (𝓝 0)

lemma Regime.subseq (h : Regime B ρ D) {k : ℕ → ℕ} (hk : StrictMono k) :
    Regime B ρ (fun m => D (k m)) :=
  ⟨h.large,h.rho,h.sub,fun _ => h.pair _,h.tend.comp hk.tendsto_atTop⟩

end Diagonal.FlatLimit
