-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.ShapeBlocks
public import Diagonal.ShapeZero
public import Diagonal.Crossing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape
open Transition
open Envelope (Blocks Dims Matrices Goes Fits Proportions)
variable {k : ℕ} {b ε δ : ℝ} {f : Family} {A : Basis} {D : Matrices}
   {N : Dims} {q : V k} {B : ∀ i, Blocks (N i) k} {C : Sq k}

/-- Uniform implication needed only for the finite Gaussian problems. -/
def GaussianLimit (b : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
  ∀ {k : ℕ}, 0 < k → ∀ (p : V k) (C : Sq k), (∀ i, 0 ≤ p i) →
    (∑ i, p i) ≤ 1 → C.PosSemidef → C.trace ≤ 1 →
    payoff b p C ≤ Phi b + ε → 1-δ ≤ size p C

theorem ramp_limit (v : V k) (hp : Proportions (N := N) B q) :
    Tendsto (fun i => ramp (B i).propn v) atTop (𝓝 (ramp q v)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact (hp j).sqrt.const_mul _

theorem near_sign_blocks (hN : Goes N) (hD : ∀ᶠ n in atTop, (D n).PosSemidef)
    (hfit : Fits (N := N) D B q C ε) (hk : 0 < k) (hq : ∀ i, 0 < q i)
    (hqt : ∑ i, q i ≤ 1) (hC : C.PosSemidef) (ht : C.trace ≤ 1)
    (hδ : 0 < δ) (hε : ε ≤ δ/16) (hs : 1-δ/16 ≤ size q C) :
    ∀ᶠ i in atTop, NearSign (D (N i)) δ := by
  obtain ⟨v,hv,hval⟩ := signed_value hk hC ht (fun i => (hq i).le) hqt
  let Q := fun x : V k => x ⬝ᵥ (C *ᵥ x)
  have hc : Continuous Q := by unfold Q dotProduct mulVec; fun_prop
  have hl := (hc.tendsto _).comp (ramp_limit v hfit.1)
  rw [ramp_id hv] at hl
  have hlow : 1 - δ/2 < Q v := by unfold Q; linarith only [hs,hval,hδ]
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hN.eventually hD,
    hl.eventually_const_lt hlow,hfit.2.2 (δ/4) (by positivity)] with i hi hd hv' he
  obtain ⟨u,hsu,hu⟩ := from_blocks hi hd (B i) C v
  refine ⟨u,hsu,?_⟩
  simp only [Q,Function.comp_apply] at hv'
  linarith only [hu,he,hv',hε]

def refs (A : Basis) : Basis := fun n => (A n).symm

theorem approx (hf : Regime f b) (ha : Near f A) (hd : ∀ᶠ n in atTop, Good (reframe f A n) (D n)) :
    Envelope.Approx b f (refs A) D := by
  have hs := (near_law hf ha).1
  have ht := CapScale.scale_of_ratio (small_d hf) hf.2.2 ha
  have he (n) : tv (f n) (reference (refs A n)) = eta (reframe f A) n := by
    rw [← Match.tv_pull,refs]
    rfl
  refine ⟨by simp_rw [he]; exact hs.2,hd.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (Prediction.limiting_error hs ht)
  filter_upwards [hd,hf.1,eventually_gt_atTop 0] with n hn hl hn'
  rw [Prediction.normalized hl.1]
  exact Prediction.change_scale hn' hn.1 hn.2.1 hn.2.2.2

theorem positive_large (hb : 0 < b) (hf : Regime f b) (ha : Near f A)
    (hd : ∀ᶠ n in atTop, Good (reframe f A n) (D n))
    (he : attains b (distance f b)) (hcomp : Envelope.Compression)
    (hclt : Envelope.BlockCLT b) (hg : GaussianLimit b) : Large D := by
  have happ := approx hf ha hd
  have hlim : Tendsto (fun n => 1 - dc (f n)) atTop (𝓝 (Phi b)) := by
    unfold attains distance cost bound at he
    simp only [ite_eq_right hb.ne'] at he
    simpa only [sub_sub_cancel] using he.const_sub 1
  intro δ hδ
  by_contra hbad
  obtain ⟨N,hn,hN⟩ := Filter.extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, ¬NearSign (D n) δ from not_eventually.mp hbad)
  obtain ⟨η,hη,hη'⟩ := hg (δ/16) (by positivity)
  let ε := min (1/4) (min (δ/16) (η/(10*b)))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ' : ε ≤ δ/16 := (min_le_right _ _).trans (min_le_left _ _)
  have he' : 10*b*ε ≤ η :=
    (le_div_iff₀' (by positivity : 0 < 10*b)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s,k,B,q,C,hs,hk,hq,hqt,hC,hct,hfit⟩ := hcomp D happ.2.1 N hn.tendsto_atTop ε hε hε'
  have hNs : Goes (N ∘ s) := hn.tendsto_atTop.comp hs
  have hbest := Envelope.best_along hf hb happ hNs (hlim.comp hNs)
  have hl := Envelope.lower_for_blocks Crossing.crossings (Correction.rotations hb) hclt hf happ
    hNs hε.le hq hC hct hfit hbest
  have hu := hη' hk q C (fun i => (hq i).le) hqt hC hct
    ((Envelope.unrotated_le_F hb.le q C).trans (hl.trans (add_le_add le_rfl he')))
  obtain ⟨i,hi⟩ := (near_sign_blocks hNs (hd.mono fun _ h => h.1) hfit hk hq hqt hC hct
    hδ hδ' hu).exists
  exact hN (s i) hi

theorem direction (hz : ZeroUpper) (hcomp : Envelope.Compression)
    (hl : ∀ b, 0 < b → Envelope.BlockCLT b) (hg : ∀ b, 0 < b →
      mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)) → GaussianLimit b) : SpectralDirection := by
  intro f b hb hf he A ha
  obtain ⟨D,hd⟩ := exist_good hf ha
  apply to_loss (near_law hf ha).1 hd
  rcases hb with rfl|⟨hb,hm⟩
  · exact zero_large hz hf ha hd he
  exact positive_large hb hf ha hd he hcomp (hl _ hb) (hg _ hb hm)

end Diagonal.Shape
