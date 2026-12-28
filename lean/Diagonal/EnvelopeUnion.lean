-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeMoments
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {n k : ℕ} {M : GaussianModel} {B : ∀ n, Blocks n M.k} {b : ℝ}

/-- Finite first and second union bounds in cube probability. Intersections
are counted in both orders, which suffices for the asymptotic limit. -/
theorem union_estimates (E : Fin k → Set (V n)) (hm : ∀ j, MeasurableSet (E j))
    {K : Set (V n)} (hK : MeasurableSet K)
    (he : ∀ x ∈ Q n, x ∈ Kᶜ ↔ ∃ j, x ∈ E j) :
    let s := ∑ j, ∫ x in E j, cube n x
    let t := ∑ j, ∑ l, if j = l then 0 else ∫ x in E j ∩ E l, cube n x
    s - t ≤ (∫ x in Kᶜ, cube n x) ∧ (∫ x in Kᶜ, cube n x) ≤ s := by
  let g (j : Fin k) := (E j).indicator (cube n)
  let p (j l : Fin k) := if j = l then (0 : Density n) else (E j ∩ E l).indicator (cube n)
  let f := Kᶜ.indicator (cube n)
  have hi := (cube_isLaw n).integrable
  have hg (j) : Integrable (g j) := hi.indicator (hm j)
  have hp (j l) : Integrable (p j l) := by
    unfold p
    split
    · exact integrable_zero _ _ _
    · exact hi.indicator ((hm _).inter (hm _))
  have hf : Integrable f := hi.indicator hK.compl
  have hn (x : V n) := (cube_isLaw n).nonneg x
  have hnn (j l) (x : V n) : 0 ≤ p j l x := by
    unfold p
    split
    · exact le_rfl
    · exact indicator_nonneg (fun _ _ => hn _) _
  have hpt (x : V n) : (∑ j, g j x) - ∑ j, ∑ l, p j l x ≤ f x ∧
      f x ≤ ∑ j, g j x := by
    by_cases hx : x ∈ Q n
    · by_cases h : x ∈ Kᶜ
      · obtain ⟨i,hi'⟩ := (he x hx).mp h
        have hf' : f x = cube n x := indicator_of_mem h _
        rw [hf', ← Finset.sum_sub_distrib]
        constructor
        · calc
            _ ≤ ∑ j, if j = i then cube n x else 0 := by
              apply Finset.sum_le_sum
              intro j _
              have hle := Finset.single_le_sum (f := fun l => p j l x)
                (fun l _ => hnn _ l _) (Finset.mem_univ i)
              by_cases hj : j = i
              · subst j
                have hi₀ : g i x = cube n x := indicator_of_mem hi' _
                rw [ite_eq_left rfl,hi₀]
                exact sub_le_self _ ((hnn i i x).trans hle)
              · rw [ite_eq_right hj, sub_nonpos]
                have hg' : g j x = p j i x := by
                  by_cases hjx : x ∈ E j <;> simp [g,p,hj,hjx,hi']
                exact hg'.trans_le hle
            _ = _ := by simp
        · rw [← show g i x = cube n x from indicator_of_mem hi' _]
          exact Finset.single_le_sum (f := fun j => g j x)
            (fun _ _ => indicator_nonneg (fun _ _ => hn _) _) (Finset.mem_univ i)
      · have h' (j) : x ∉ E j := fun hj => h ((he x hx).mpr ⟨j,hj⟩)
        simp [g,f,h,h']
        exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hnn j l x
    · simp [g,f,Set.indicator,cube_off_Q x hx]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hnn j l x
  have hgi := integrable_finsetSum Finset.univ fun j _ => hg j
  have hpi := integrable_finsetSum Finset.univ fun j _ =>
    integrable_finsetSum Finset.univ fun l _ => hp j l
  have hls := integral_mono (hgi.sub hpi) hf (fun x => (hpt x).1)
  have hus := integral_mono hf hgi (fun x => (hpt x).2)
  have hg' (j) : (∫ x, g j x) = ∫ x in E j, cube n x := integral_indicator (hm _)
  have hp' (j) : (∫ x, ∑ l, p j l x) =
      ∑ l, if j = l then 0 else ∫ x in E j ∩ E l, cube n x := by
    rw [integral_finsetSum _ (fun l _ => hp j l)]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j = l
    · simp [p,hj]
    · simp [p,hj,integral_indicator ((hm j).inter (hm l))]
  simp only [Pi.sub_apply, integral_sub hgi hpi, integral_finsetSum _ (fun j _ => hg j),
    integral_finsetSum _ (fun j _ => integrable_finsetSum Finset.univ fun l _ => hp j l),
    hg', hp', f, integral_indicator hK.compl] at hls hus
  exact ⟨hls,hus⟩

namespace Cuts

variable (X : Cuts b M B)
def enlarged (L : ℝ) (n : ℕ) (j : Fin M.k) :=
  {x | X.s n j + L * rate b n < |X.u n j ⬝ᵥ x|}

/-- The mass lost in a thin interval beyond one threshold. -/
def Thin : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ j, Tendsto (fun n =>
    ((∫ x in X.cap n j, cube n x) - ∫ x in X.enlarged L n j, cube n x) / rate b n)
    atTop (𝓝 0)

/-- The two-cap intersection estimate at the original thresholds. -/
def PairOverlap : Prop :=
  ∀ j l, j ≠ l → Tendsto (fun n =>
    (∫ x in X.cap n j ∩ X.cap n l, cube n x) / rate b n) atTop (𝓝 0)

variable {X}

theorem tails_of_pairs (hb : 0 < b) (hthin : X.Thin) (hp : X.PairOverlap) :
    X.TailEstimate := by
  intro L hL
  let E := X.enlarged L
  have hm (n : ℕ) (j) : MeasurableSet (E n j) :=
    measurableSet_lt measurable_const (dot_cont _).abs.measurable
  have hs (j) : Tendsto (fun n => (∫ x in E n j, cube n x) / rate b n)
      atTop (𝓝 (X.l j)) := by
    have ht := (hthin L hL j).const_sub (X.l j)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [X.levels, rate_pos hb] with n hn hr
    have he : (∫ x in X.cap n j, cube n x) = X.l j * rate b n := (hn j).2
    rw [he, sub_div, mul_div_cancel_right₀ _ hr.ne', sub_sub_cancel]
  let t := fun n (j l : Fin M.k) => if j = l then (0 : ℝ) else
    ∫ x in E n j ∩ E n l, cube n x
  have ht (j l) : Tendsto (fun n => t n j l / rate b n) atTop (𝓝 0) := by
    by_cases he : j = l
    · simp [t,he]
    simp only [t, ite_eq_right he]
    refine squeeze_zero' ?_ ?_ (hp j l he)
    · filter_upwards [rate_pos hb] with n hn
      exact div_nonneg (integral_nonneg (cube_isLaw n).nonneg) hn.le
    · filter_upwards [rate_pos hb] with n hn
      have hE (i) : E n i ⊆ X.cap n i := fun x hx =>
        lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hL hn.le)) hx
      exact div_le_div_of_nonneg_right
        (setIntegral_mono_set (cube_isLaw n).integrable.integrableOn
          (Eventually.of_forall (cube_isLaw n).nonneg)
          (Eventually.of_forall (inter_subset_inter (hE j) (hE l)))) hn.le
  have hsum : Tendsto (fun n => (∑ j, ∫ x in E n j, cube n x) / rate b n) atTop (𝓝 1) := by
    simpa [Finset.sum_div, X.total] using tendsto_finsetSum Finset.univ (fun j _ => hs j)
  have herr : Tendsto (fun n => (∑ j, ∑ l, t n j l) / rate b n) atTop (𝓝 0) := by
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ
      (fun j _ => tendsto_finsetSum Finset.univ fun l _ => ht j l)
  have h₁ := hsum.sub herr
  rw [sub_zero] at h₁
  have hbound := (X.levels.and (rate_pos hb)).mono fun n hn => by
    have hK : Body (X.inflated L n) :=
      (cut_body (axes (B n) X.O) (s := fun j => X.s n j + L * rate b n)
        (fun j => add_pos_of_pos_of_nonneg (hn.1 j).1 (mul_nonneg hL hn.2.le))).1
    exact union_estimates (E n) (hm n) hK.1.measurableSet (by
      intro x hx
      simp [E, enlarged, u, inflated, cut, hx])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ hsum ?_ ?_
  · filter_upwards [hbound,rate_pos hb] with n hn hp'
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hn.1 hp'.le
  · exact (hbound.and (rate_pos hb)).mono fun _ hn => div_le_div_of_nonneg_right hn.1.2 hn.2.le

end Cuts
end Envelope
end Diagonal

