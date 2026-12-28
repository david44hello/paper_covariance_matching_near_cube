-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelProduct
public import Diagonal.ParallelSlice
public import Diagonal.ParallelGeometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

/-! Lemma 2.3, upper bound. The transverse coordinate is the signed
standardized regression residual. We use the continuous cutoff in
ParallelProfile and prove the requisite splitting for its product tests
in ParallelProduct. No splitting hypothesis is needed. -/

section
variable {D : ℕ → Data} {P : Prob}

lemma averages_limit (ht : Tendsto (fun n => (D n).prob) atTop (𝓝 P))
    (h : Failure D) (r b : ℝ) :
    Averages (fun n => (D n).profile r b) (∫ x, taper r b x.1 ∂M P) := by
  intro a _
  have hw (t) : |taper r b t| ≤ 1 := by
    rw [abs_of_pos (taper_pos _ _ _)]
    exact taper_one _ _ _
  have hh := weak ht (g := fun x => taper r b x.1 * tent a x.2)
    (((taper_cont r b).comp continuous_fst).mul ((tent_cont a).comp continuous_snd)) 1
    (by
      intro x
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (tent_bound _ _)).trans (hw _))
  have H : Direct.Limit P := ⟨standard_limit h ht, D, ht⟩
  rw [H.taper_product r b (tent_cont a)] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  exact (D n).profile_test r b (tent_cont a) 1 (tent_bound a)

lemma cap_limit (h : Failure D) (ht : Tendsto (fun n => (D n).prob) atTop (𝓝 P))
    {r b : ℝ} (he : Endpoint D r b) :
    ∀ᵐ x ∂M P, r*x.1 ≤ b := by
  let q := ∫ x, taper r b x.1 ∂M P
  have hi : Integrable (fun x => taper r b x.1) (M P) :=
    Integrable.of_bound ((taper_cont r b).comp continuous_fst).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (taper_pos _ _ _).le]
        exact taper_one _ _ _)
  have hq : 0 < q := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (taper_pos _ _ _).le) hi).mpr
    rw [show Function.support (fun x : Plane => taper r b x.1) = univ by
      ext x; simp [Function.mem_support,(taper_pos r b x.1).ne']]
    simp
  have hq' : 1 ≤ q := by
    by_contra! hn
    obtain ⟨σ,hσ,hσ',hN⟩ := no_peak (fun n => (D n).slice r b) hq hn
      (averages_limit ht h r b)
    obtain ⟨c,hc,hc'⟩ := he
    obtain ⟨n,⟨t,ht₁,ht₂,ht₃⟩,h₁,h₂⟩ := (hc'.and (hN.and (h.core hσ hσ' hc))).exists
    have ht' := h₁ t ht₁ (ht₂.trans (sub_le_self _ (mul_pos hc (D n).spos).le))
    rw [(D n).endpoint _ _ ht₃] at ht'
    exact (not_lt_of_ge (h₂ t ht₂)) ht'
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.mpr (taper_one r b x.1))
    ((integrable_const (μ := M P) (1:ℝ)).sub' hi)).mp (by
      rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
      have hle := integral_mono hi (integrable_const (1:ℝ)) (fun x => taper_one _ _ _)
      rw [integral_const,probReal_univ,one_smul] at hle
      exact sub_eq_zero.mpr (le_antisymm hq' hle))
  filter_upwards [hz] with x hx
  exact taper_eq.mp (sub_eq_zero.mp hx).symm

end

lemma impossible {D : ℕ → Data} (h : Failure D) : False := by
  obtain ⟨P,k,hk,ht⟩ := compact D
  have hP := standard_limit (h.subseq hk) ht
  have hc : ∀ n, (D (k n)).s ∈ Icc (0:ℝ) (9/20) := fun _ =>
    ⟨(Data.spos _).le,Data.small _⟩
  obtain ⟨s,hs,l,hl,ht'⟩ := isCompact_Icc.tendsto_subseq hc
  let E := fun n => D (k (l n))
  have hE : Failure E := (h.subseq hk).subseq hl
  have hp : Tendsto (fun n => (E n).prob) atTop (𝓝 P) := ht.comp hl.tendsto_atTop
  have hlim : Tendsto (fun n => (E n).s) atTop (𝓝 s) := ht'
  rcases hs.1.eq_or_lt with h0|hs'
  · subst s
    have hw (n : ℕ) : ∀ᵐ x ∂M P, (n:ℝ)*x.1 ≤ 1 := by
      filter_upwards [cap_limit hE hp
        (hE.endpoint_zero hlim (show 0 < 1 / ((n:ℝ)+1) by positivity))] with x hx
      rw [one_mul,le_div_iff₀ (by positivity)] at hx
      by_cases hx' : 0 ≤ x.1
      · linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hx').le).trans zero_le_one
    have hn : ∀ᵐ x ∂M P, 0 ≤ -x.1 := by
      filter_upwards [ae_all_iff.mpr hw] with x hx
      by_contra! h'
      obtain ⟨n,hn⟩ := exists_nat_gt (1/x.1)
      exact (not_lt_of_ge (hx n)) ((div_lt_iff₀ (by linarith : 0 < x.1)).mp hn)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hP.int.neg).mp (by
      rw [integral_neg,hP.centered,neg_zero])
    have hh : (∫ x, x.1^2 ∂M P) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      change -x.1 = 0 at hx
      simp [neg_eq_zero.mp hx]
    exact zero_ne_one (hh.symm.trans hP.variance)
  have hup := cap_limit hE hp (hE.endpoint_pos hlim hs' abs_one)
  have hlo := cap_limit hE hp
    (hE.endpoint_pos hlim hs' (r := -1) (by norm_num))
  have hsq := integral_mono_ae (integrable_of_integral_eq_one hP.variance)
    (integrable_const ((3/4:ℝ)^2)) (by
      filter_upwards [hup,hlo] with x hx hy
      nlinarith)
  rw [hP.variance,integral_const,probReal_univ,one_smul] at hsq
  norm_num at hsq

lemma failure (h : ¬ ∃ C : ℝ, 0 < C ∧ AngleUpper C) : ∃ D, Failure D := by
  have aux (m : ℕ) : ∃ d : Data, ((m:ℝ)+1)*Z d.f < d.s := by
    have hn : ¬ AngleUpper ((m:ℝ)+1) := fun ha => h ⟨_,by positivity,ha⟩
    unfold AngleUpper at hn
    push Not at hn
    obtain ⟨n,f,hf,ho,i,j,hij,hg,hs⟩ := hn
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have hz : 0 ≤ Z f := by
        nlinarith [scalar_sum OneDim.scalar hf ho,sq_nonneg (meanNorm f)]
      have hp := lt_of_le_of_lt (mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) hz) hs
      exact ⟨⟨n,f,hf,ho,i,j,hij,hg,hp⟩,hs⟩
  choose D hD using aux
  refine ⟨D,⟨?_⟩⟩
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun n => div_nonneg (D n).nonneg (D n).spos.le) (fun n => ?_) ht
  rw [div_le_div_iff₀ (D n).spos (by positivity)]
  linarith only [hD n]

/-- Upper half of Lemma 2.3. -/
theorem angleUpper : ∃ C : ℝ, 0 < C ∧ PeakProof.AngleUpper C := by
  by_contra h
  obtain ⟨D,hD⟩ := failure h
  exact impossible hD

end Diagonal.Parallel
