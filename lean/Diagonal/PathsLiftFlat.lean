-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftContinuity
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}
variable {i : Fin (n+1)} {t s H K A q : ℝ}

/-- Extend an almost-everywhere projection bound to every point of the
open positive profile, separately for each bounded measurable test. -/
theorem interior_dom (hf : IsLaw f) (ho : OnCube f)
    (ht : t ∈ interior {x | 0 < marginal f i x}) (ht' : |t| < 1)
    (hd : ∀ᵐ x, |x| ≤ 1 → Dom2 (sectionAt f i x) s) :
    Dom2 (sectionAt f i t) s := by
  intro j k W hdep hw hb
  have hh := section_test hf ho ht hw (K := 2)
    (fun x hx => by rw [abs_of_nonneg (hb x hx).1]; exact (hb x hx).2)
  by_contra! hn
  have h1 := hh.eventually (lt_mem_nhds hn)
  have h2 := (continuous_abs.continuousAt (x := t)).eventually (gt_mem_nhds ht')
  obtain ⟨x,⟨h3,h4⟩,h5⟩ := mem_closure_iff_nhds.mp
    (Measure.dense_of_ae hd t) _ (h1.and h2)
  exact (not_lt.mpr (h5 h4.le j k W hdep hw hb)) h3

theorem cube_eval (j : Fin n) {W : ℝ → ℝ} (hc : Continuous W) (hk : 0 < K)
    (hb : ∀ x, |x| ≤ 1 → |W x| ≤ K) :
    (∫ y : V n, W (y j)*cube n y) = ∫ x, W x*line x := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    have he := eval_coordinate (cube_isLaw _) cube_off_Q (show BoundedTest W K from
      ⟨hc,hk,hb⟩) j
    have hm : marginal (cube (m+1)) j = line := by
      ext t
      simp [marginal,sectionAt,cube_split,integral_const_mul,cube_mass]
    rw [hm] at he
    exact he.2.symm

theorem close_at (hf : IsLaw f) (ho : OnCube f) {P : Law (Fin n)} (hp : Represents f i t P)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hd : Dom2 (sectionAt f i t) ((1+s)/2))
    (hl : |shift f i t| ≤ s) (j : Fin n) (W : ℝ → ℝ) (hw : Continuous W)
    (hk : 0 ≤ K) (hb : ∀ x, |x| ≤ 1 → |W x| ≤ K) :
    |expect P (fun y => W (coordinate j y)) - ∫ x, W x * line x| ≤ 8*s*K := by
  obtain ⟨hg,hc⟩ := cond_law hf ho i t hp.1
  have he := hp.2 (fun x => W (x j)) (hw.comp (continuous_apply j))
  change |expect P (fun y => W (coords y j)) - _| ≤ _
  rw [he]
  rcases hk.eq_or_lt with h0|hk
  · have h1 (x : ℝ) (hx : |x| ≤ 1) : W x = 0 := abs_nonpos_iff.mp ((hb x hx).trans h0.ge)
    have h2 (y : V n) : W (y j)*Affinity.cond f i t y = 0 := by
      by_cases hy : y ∈ Q n
      · rw [h1 _ (hy j),zero_mul]
      rw [hc _ hy,mul_zero]
    have h3 (x : ℝ) : W x*line x = 0 := by
      by_cases hx : |x| ≤ 1
      · rw [h1 _ hx,zero_mul]
      simp [line,hx]
    simp [h2,h3,← h0]
  have h1 := test_diff hg hc (dom_cond hs hs' hp.1 hl hd) j j (fun x => W (x j)/K)
    (fun _ _ a _ => by rw [a]) ((hw.comp (continuous_apply j)).measurable.div_const _)
    (fun x hx => by rw [abs_div,abs_of_pos hk,div_le_one hk]; exact hb _ (hx j))
  simp only [div_mul_eq_mul_div,integral_div] at h1
  rw [← sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk,cube_eval j hw hk hb] at h1
  linarith only [h1]

theorem shift_small (E : Expansion (marginal f i) A q) (ht : |t| ≤ 1/2)
    (hd : A*q ≤ 1/1024) (h : A*q ≤ s^2/1024) (hs : 0 < s) :
    |shift f i t| ≤ s := by
  have hm := (expansion_bounds E (by linarith : A*q ≤ 1/512) (by linarith : |t| < 1)).1
  apply hm.trans
  have he : Real.sqrt (A*q) ≤ s/32 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
  unfold majorant
  linarith only [he,mul_le_mul_of_nonneg_left (kernel_small t ht) (Real.sqrt_nonneg (A*q))]

theorem regular (hf : IsLaw f) (ho : OnCube f) (E : Expansion (marginal f i) A q)
    (hd : A*q ≤ 1/1024) :
    ∃ P : ℝ → Law (Fin n), ∀ t ∈ core (A*q), Represents f i t (P t) := by
  have h0 : 0 ≤ A*q := (abs_nonneg _).trans E.height
  have he (x : ℝ) : ∃ P, x ∈ core (A*q) → Represents f i x P := by
    by_cases hx : x ∈ core (A*q)
    · change |x| < 1-64*(A*q) at hx
      have h1 : x ∈ wide (A*q) := show |x| < 1-8*(A*q) by linarith
      obtain ⟨P,hP⟩ := represents_exists hf ho i (marginal_wide E hd h1)
      exact ⟨P,fun _ => hP⟩
    exact ⟨⟨Measure.dirac (clip 0),inferInstance⟩,fun h => (hx h).elim⟩
  exact Classical.skolem.mp he

end Diagonal.Paths.Lifting
