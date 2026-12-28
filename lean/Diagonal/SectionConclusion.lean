-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Discrepancy

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
open StripProof

variable {n : ℕ} {f : Density (n+2)} {p H : ℝ}

theorem deficit_limit {A D l : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 ≤ D)
    (hl : (1/24:ℝ) * (D + p*l) ≤ A) (ha : A ≤ H*p^3)
    (hsmall : 10^20 * H*p ≤ 1) :
    2*l ≤ 1 / 10^16 := by
  have h1 : l ≤ 24*H*p^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hd,hl,ha]
  have h2 := mul_le_mul_of_nonneg_right hsmall hp.le
  linarith only [h1,h2,hp']

theorem central_estimate (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
    (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p ≤ 1/108) (hk : Peak f p)
    (hsmall : 10^20 * H*p ≤ 1) :
    CentralBounds (sectionQ i k s f p) p 1 profileConstant H
      (loss f p i (i.succAbove k) s) := by
  let r := radius p
  let q := sectionQ i k s f p
  let A := loss f p i (i.succAbove k) s
  have hp1 : p < 1 := by linarith
  obtain ⟨hr,hr',he⟩ := radius_facts hp hp1
  have hq := sectionQ_law i k s hf ho hp hk
  have hs := shape i k s hf ho hp hk
  obtain ⟨hm,hD⟩ := sectionQ_inner_mass i k s hf ho hp hp1 hk
  obtain ⟨hrp,hd,hM,hgap⟩ := section_size hp (by linarith) rfl hq hD hm
  have hr2 : r ≤ 1/2 := hrp.trans (by linarith)
  have hmpos := hp.trans_le hM.1
  have hsc : 1 * innerMean q r^2 ≤ innerDeficit q r := by
    rw [one_mul]
    exact inner_variance hs hr' hmpos
  have hl := Interior.strips_loss zero_lt_one hp (le_min (by linarith) hp')
    hd hM hgap hsc (sectionQ_first i k s hf ho hp hp1 hk)
    (sectionQ_second_loss i k s hf ho hp hp1 hk)
  have hnon : 0 ≤ innerDeficit q r := (mul_nonneg zero_le_one (sq_nonneg _)).trans hsc
  have hex (h : A ≤ H*p^3) :
      2*innerDeficit q r ≤ 1/10^16 := deficit_limit hp hp1.le hd.1 hl h hsmall
  refine ⟨hsc,?_,?_⟩
  · intro h
    obtain ⟨E⟩ := inner_expansion hs hr' hmpos (hex h)
    have ha := discrepancy_intermediate hp hr hr2 hmpos hM.2 hm hd.1
      (sectionQ_squares i k s hf ho hp hp1 hk).2
      (rescaled_law hs (sub_pos.mpr hr') hmpos) E (hex h)
    exact discrepancy_bound hp hp1.le hd.1 hd.2 hnon hl ha
  · intro h
    obtain ⟨E⟩ := inner_expansion hs hr' hmpos (hex h)
    have h4 : innerMass q r ≤ 4*r := by
      apply hM.2.trans
      unfold r
      nlinarith
    exact (profile_height hr hr2 hmpos h4 E (hex h)).mono fun _ ht =>
      ht.trans (mul_le_mul_of_nonneg_right (by norm_num [profileConstant]) hr.le)

def cutoff (H : ℝ) := min (1/108) (1/(10^20 * H))

/-- All §9 interior, transverse, mass and distance estimates for the actual
projection. These hold for either sign, without a pair condition. -/
theorem full_section (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool) (hH : 0 < H)
    (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hp' : p ≤ cutoff H) (hk : Peak f p) :
    SectionEstimates f p i (i.succAbove k) s (sectionQ i k s f p)
      (radius p) 1 (sectionConstant profileConstant) H := by
  obtain ⟨hp1,hp2⟩ := le_min_iff.mp hp'
  have hs : 10^20 * H*p ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hp2
  have hss : 49152 * H*p ≤ 1 := by linarith [mul_pos hH hp]
  exact assemble_section i k s hf ho hp (by linarith) hk zero_lt_one hp1
    (by norm_num [profileConstant]) hss (central_estimate i k s hf ho hp hp1 hk hs)

theorem ordered (hH : 0 < H) :
    OrderedSections 1 (sectionConstant profileConstant) H (cutoff H) := by
  intro m g a hn hg ho ha ha' hk _ i j hij _
  match m with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    exact ⟨_,full_section i k _ hH hg ho ha ha' hk⟩

/-- Theorem 1.2 reduced to the upper half of Lemma 2.3 and the two
stability theorems, with every argument from §9 discharged. -/
theorem from_stability {H L C : ℝ}
    (hH : ∀ {n : ℕ} {f : Density n}, 2 ≤ n → IsLaw f → OnCube f → Pair f (9/10) →
      J f ≤ H * Z f)
    (hL : ∀ {n : ℕ} {f : Density n}, 2 ≤ n → IsLaw f → OnCube f → Pair f (9/10) →
      linearError f ≤ L * Z f)
    (hangle : AngleUpper C) :
    ∃ p₁ c M : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p₁ c M := by
  have hscalar : ScalarVariance := by
    intro m g hg ho i
    have h := OneDim.scalar g hg ho i
    linarith [sq_nonneg (mean g i)]
  have hT : 0 < 2 * (8 * (1 + C^2)) := by positivity
  exact theorem_1_2 hH hL hscalar hangle zero_lt_one (le_max_left _ _)
    (by unfold cutoff; positivity) (ordered hT)

end PeakProof
end Diagonal
