-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityTransfer
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

def Off (f : Density n) (s : ℝ) := ∀ i j, i ≠ j → |cov f i j| ≤ s

def Small (B s : ℝ) (f : Density (n+1)) := z B f ≤ s ∧ Off f s ∧ Flat f s

theorem Small.mono {B s t : ℝ} {f : Density (n+1)} (h : Small B s f) (hst : s ≤ t) :
    Small B t f := by
  refine ⟨h.1.trans hst, fun i j hij => (h.2.1 i j hij).trans hst, ?_⟩
  intro i
  filter_upwards [h.2.2 i] with x hx
  exact fun hy => (hx hy).trans hst

/-- Lemma 5.2 in uniform epsilon-delta form, including dimension one. -/
def Diffuse (B : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      (∑ i, meanDrift f i) ≤ η * z B f ∧ (∑ i, vMarg f i) ≤ C * z B f

/-- The consequence of triple flatness used before applying induction. -/
def SliceControl (B ρ : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f →
    Small B s f → SlicePairs ρ f

/-- Intermediate conclusions at the inner box, before the change of score.
The gap depends on the fixed clipping threshold and precedes the choice of t. -/
def BoxEstimates (B ρ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ gap : ℝ, 0 < gap ∧
    ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧
      ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
        ∃ P : Box (m+1), P.loss ≤ t ∧ 1 - P.loss ≤ P.mass f ∧
          Off (P.inner f) s ∧ Flat (P.inner f) s ∧
          meanNorm (P.inner f) ≤ meanNorm f + 16 * P.loss ∧
          P.removedScore f ≤ (2-gap)*P.loss

/-- The same c works simultaneously for all dimensions, for both the
rescaled box and the original density. -/
theorem corrected_bound {B κ ρ : ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hd : Diffuse B) (hp : SliceControl B ρ) (he : BoxEstimates B ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, Bound B ρ c m := by
  have hb0 : 0 < B := by linarith
  obtain ⟨s₀,C,hs₀,hC,hd₀⟩ := hd (1 / (2*B)) (by positivity)
  obtain ⟨s₁,hs₁,hp₁⟩ := hp
  let s := min 1 (min s₀ s₁)
  have hs0 : 0 < s := by unfold s; positivity
  obtain ⟨gap,hg,he₁⟩ := he s hs0 (min_le_left _ _)
  let t := min (1/2) (gap / 2 / (238 + 288*B))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have hbudget : (238 + 288*B)*t ≤ gap/2 :=
    (le_div_iff₀' (by positivity : 0 < 238 + 288*B)).mp (min_le_right _ _)
  obtain ⟨δ,hδ,he₂⟩ := he₁ t ht
  let d := min δ (min (t^2) (s/2))
  have hd0 : 0 < d := by unfold d; positivity
  let c := min (d/2) (min (gap/4) (1/4/C))
  have hc : 0 < c := by unfold c; positivity
  have hcd : c ≤ d/2 := min_le_left _ _
  have hcg : c ≤ gap/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcC : c*C ≤ 1/4 :=
    (le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,hc,?_⟩
  intro m
  induction m with
  | zero => exact zero_bound B ρ c
  | succ m ih =>
    have hsmall : ∀ g : Density (m+1), IsLaw g → OnCube g → Small B s g →
        c * J g ≤ z B g := by
      intro g hg ho hu
      have hu₀ := hu.mono (show s ≤ s₀ from (min_le_right _ _).trans (min_le_left _ _))
      have hu₁ := hu.mono (show s ≤ s₁ from (min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨hD,hV⟩ := hd₀ g hg ho hu₀
      refine flat_step hg ho ih (hp₁ g hg ho hu₁) hu.2.2 (z_nonneg hs hk hb hg ho)
        ?_ hV hc hcC
      refine le_trans (mul_le_mul_of_nonneg_left hD hb0.le) ?_
      apply le_of_eq
      field_simp
    intro f hf ho hpair
    rcases le_total d (z B f) with hlarge | hz
    · exact le_trans (mul_le_mul_of_nonneg_left (J_le_two hf) hc.le) (by linarith)
    have hzδ : z B f ≤ δ := hz.trans (min_le_left _ _)
    have hzt : z B f ≤ t^2 := hz.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hzs : z B f ≤ s/2 := hz.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨P,hl,hq,hoff,hflat,hm,hr⟩ := he₂ f hf ho hpair hzδ
    have hq0 : 1/2 ≤ P.mass f := by linarith
    have hqpos : 0 < P.mass f := by linarith
    have hg' := P.inner_law hf hqpos
    have ho' := P.inner_onCube f
    have hcomp := P.transfer_z hf ho hs hk hb ht ht1 hzt hl hq hm hr hbudget
    have hu : z B (P.inner f) ≤ s := by
      linarith only [hcomp, hzs, mul_le_mul_of_nonneg_right hq0 (z_nonneg hs hk hb hg' ho'),
        mul_nonneg hg.le P.loss_nonneg]
    have hres := mul_le_mul_of_nonneg_left (hsmall _ hg' ho' ⟨hu,hoff,hflat⟩) hqpos.le
    have hJ := mul_le_mul_of_nonneg_left (P.transfer_J hf hqpos hq) hc.le
    linarith only [hres, hJ, hcomp, mul_le_mul_of_nonneg_right hcg P.loss_nonneg]

theorem hellinger_of_box {B κ ρ : ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hd : Diffuse B) (hp : SliceControl B ρ) (he : BoxEstimates B ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (f : Density m), IsLaw f → OnCube f → Pair f ρ →
      J f ≤ C * Z f := by
  obtain ⟨c,hc,hh⟩ := corrected_bound hs hk hb hd hp he
  have : 0 < B-3 := by linarith
  refine ⟨(1 + (B-3)/κ)/c, by positivity, ?_⟩
  intro m f hf ho hpair
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  exact (hh m f hf ho hpair).trans (z_le hs hk hb hf ho)

end Affinity
end Diagonal

