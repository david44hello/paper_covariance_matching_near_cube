-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Criterion
public import Diagonal.PriceSums
public import Diagonal.PriceTest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open PriceSums
variable {n : ℕ} {g : Density n}

def weight (x : V n) : V n := fun i => endpointWeight (x i)
def slope (u x : V n) : V n :=
  fun i => (if 0 ≤ u i then (1:ℝ) else -1) * endpointSlope (x i)
def curvature (x : V n) : V n := fun i => 3 * x i ^ 2 - 1
def radialScore (g : Density n) := ∫ x, D (curvature x) ∂omittedLaw g
def weightedCross (g : Density n) :=
  ∫ x, D (curvature x) / Real.sqrt n *
    ((∑ i, (weight x i - 2/15)) / Real.sqrt n) ∂omittedLaw g
def slopeSquare (g : Density n) (u : V n) :=
  ∫ x, ((∑ i, slope u x i) / Real.sqrt n) ^ 2 ∂omittedLaw g
def pairScore (g : Density n) (u : V n) :=
  ∫ x, pairSum (weight x) (slope u x) (curvature x) ∂omittedLaw g

theorem support_omitted (hg : IsLaw g) : ∀ᵐ x ∂omittedLaw g, x ∈ Q n := by
  rw [ae_iff]
  have h : {x | ¬x ∈ Q n} = (Q n)ᶜ := rfl
  rw [h, omittedLaw, LogConcaveEntropy278.densityMeasure,
    withDensity_apply _ (Q_body n).1.measurableSet.compl]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem (Q_body n).1.measurableSet.compl] with x hx
  simp [omitted, cube_off_Q x hx, hg.nonneg x]

theorem weights_bound {x : V n} (hx : x ∈ Q n) (u : V n) (i : Fin n) :
    |weight x i| ≤ 1 ∧ |slope u x i| ≤ 1 ∧ |curvature x i| ≤ 2 := by
  have ha := hx i
  have hs : x i ^ 2 ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hw : max 0 (1 - x i ^ 2) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by nlinarith)⟩
  have hw' := hw.1
  have hw'' := hw.2
  refine ⟨?_,?_,?_⟩
  · rw [weight,endpointWeight,abs_of_nonneg (by positivity)]
    nlinarith
  · simp only [slope, endpointSlope, abs_mul, abs_neg, abs_of_nonneg hw']
    have hl := (mul_le_of_le_one_right (abs_nonneg (x i)) hw'').trans ha
    split <;> simpa using hl
  · unfold curvature
    rw [abs_le]
    constructor <;> nlinarith

theorem price_test {C : ℝ} (hg : IsLaw g) (ht : 0 < tv g (cube n)) (hn : 0 < n)
    (u : V n) (hp : -(C * n) ≤ pairScore g u) :
    slopeSquare g u - weightedCross g - (C + 3) ≤ (2/15) * radialScore g := by
  let := omitted_prob hg ht
  exact expected_D_lower_bound (w := weight) (w' := slope u) (w'' := curvature)
    (P := omittedLaw g) (2/15) hn
    (fun i => (show Continuous (fun x : V n => weight x i) by
      unfold weight endpointWeight; fun_prop).aestronglyMeasurable)
    (fun i => (show Continuous (fun x : V n => slope u x i) by
      unfold slope endpointSlope; fun_prop).aestronglyMeasurable)
    (fun i => (show Continuous (fun x : V n => curvature x i) by
      unfold curvature; fun_prop).aestronglyMeasurable)
    ((support_omitted hg).mono fun _ hx i => (weights_bound hx u i).1)
    ((support_omitted hg).mono fun _ hx i => (weights_bound hx u i).2.1)
    ((support_omitted hg).mono fun _ hx i => (weights_bound hx u i).2.2) hp

variable {f : Family} {A : Basis} {b : ℝ} {u : ∀ n, V n}

/-- Quantitative inputs for the cost argument after choosing signs of the
coordinates as in the diagonal from the rigidity criterion. -/
structure CostInputs (g : Family) (u : ∀ n, V n) (C : ℝ) : Prop where
  entropy : ∀ᶠ n in atTop, eta g n * radialScore (g n) - C * eta g n ≤ G (g n)
  pairs : ∀ᶠ n in atTop, -(C * n) ≤ pairScore (g n) (u n)
  first : Tendsto (fun n => slopeSquare (g n) (u n) / Real.log (1 / eta g n))
    atTop (𝓝 (6 * (2/15)^2))
  mixed : Tendsto (fun n => weightedCross (g n) / Real.log (1 / eta g n)) atTop (𝓝 0)

theorem cost_lower {C : ℝ} (hf : Regime f b) (ha : Near f A)
    (hc : CostInputs (reframe f A) u C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 4/5 - ε ≤ price f n := by
  let g := reframe f A
  obtain ⟨hs,hg⟩ := near_law hf ha
  have hlog := CapScale.log_inv_atTop hs
  let L (n : ℕ) := Real.log (1 / eta g n)
  have hz (t : ℝ) : Tendsto (fun n => t / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  let low (n : ℕ) := (slopeSquare (g n) (u n) / L n - weightedCross (g n) / L n -
    (C + 3) / L n) / (2/15) - C / L n
  have hl : Tendsto low atTop (𝓝 (4/5)) := by
    have h := ((((hc.first.sub hc.mixed).sub (hz (C+3))).div_const (2/15)).sub (hz C))
    rw [show (6 * ((2:ℝ)/15)^2 - 0 - 0) / (2/15) - 0 = 4/5 by norm_num] at h
    exact h
  have hr := CapScale.entropyScale_ratio (small_d hf) ha
  unfold ratio at hr
  have he := hl.mul hr
  rw [mul_one] at he
  intro ε hε
  filter_upwards [he.eventually_const_lt (sub_lt_self _ hε),hc.pairs,hc.entropy,
    hf.1,hg,(small_d hf).1,hlog.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n hlow hpair hcost hfn hgn hd hlpos hn
  have hx := price_test hgn.1 hgn.2 hn (u n) hpair
  have hd0 : 0 < entropyScale (d (f n)) :=
    mul_pos hd.1 (Real.log_pos (one_lt_one_div hd.1 hd.2))
  have hG : G (g n) = G (f n) := gap_frame hfn.1 _ _
  have hp : 0 < L n := hlpos
  have he0 : 0 < eta g n := hgn.2
  have htest : low n * entropyScale (eta g n) ≤ G (g n) := by
    refine le_trans ?_ hcost
    change low n * (eta g n * L n) ≤ eta g n * radialScore (g n) - C * eta g n
    unfold low
    field_simp
    change slopeSquare (g n) (u n) - weightedCross (g n) - (C+3) ≤ (2/15) * radialScore (g n) at hx
    linarith only [hx]
  exact hlow.le.trans (by
    rw [price, ← hG, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right htest hd0.le)

theorem price_corollary (hr : RigidityClaim) (hcap : CapAsymptotics) (h14 : OverlapClaim)
    (hz : SmallCrossings) (hrow : ZeroRows) (hclt : AxisLimit)
    (hcost : ∀ {b : ℝ} {f : Family}, initial b → Regime f b → ∀ A, Near f A →
      ∀ u : ∀ n, V n, (∀ᶠ n in atTop, Signed (u n)) →
        concentrated (reframe f A) u → ∃ C, CostInputs (reframe f A) u C) : PriceClaim := by
  intro b hb
  refine ⟨?_,sharp_examples hcap h14 hz hrow hclt hb⟩
  intro f hf hd
  obtain ⟨A,ha⟩ := exists_near hf
  have h := (hr b hb f hf).2.2 A ha
  obtain ⟨u,hs,hu⟩ := h.1.mp hd
  obtain ⟨C,hc⟩ := hcost hb hf A ha u hs ((h.2 u hs).mp hu)
  exact cost_lower hf ha hc

end Transition
end Diagonal
