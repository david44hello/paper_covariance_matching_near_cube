-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.DiamondMoments
public import Diagonal.Fiber
public import Diagonal.Strips

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
open StripProof

variable {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) (s : Bool)
  {f : Density (n+2)} {p K H κ : ℝ}

theorem swap_section (f : Density (n+2)) (p u w : ℝ) :
    sectionQ i k s f p u w = sectionQ i k (!s) f p w u := by
  have h (z : V n) : fill i k s (![u,w],z) = fill i k (!s) (![w,u],z) := by
    cases s <;> simp [fill, orient, add_comm u w, neg_sub]
  simp only [sectionQ,diamondQ,h]

theorem trans_concave
    (hf : IsLaw f) (ho : OnCube f) (hp : 0 < p) (hk : Peak f p) (u : ℝ) :
    let q := sectionQ i k s f p
    ConcaveOn ℝ {w | 0 < q u w} (fun w => Real.log (q u w)) := by
  have he : sectionQ i k s f p u = (fun w => sectionQ i k (!s) f p w u) :=
    funext (swap_section i k s f p u)
  dsimp only
  rw [he]
  exact (sectionQ_law i k (!s) hf ho hp hk).log_concave u

theorem shifted_gain (hf : IsLaw f) (ho : OnCube f)
    (hp : 0 < p) (hp' : p < 1) (hk : Peak f p) (hK : 0 ≤ K)
    (hdepth : ∀ᵐ u ∂volume.restrict (core (1-radius p)),
      4 * missing (sectionQ i k s f p) (radius p) u ≤ radius p / 2)
    (hprof : ∀ᵐ u ∂volume.restrict (core (1-radius p)),
      marginal (sectionQ i k s f p) u ≤ K * radius p) :
    let q := sectionQ i k s f p
    let r := radius p
    gain f p i (i.succAbove k) s ≤
      4 * VarianceIntegral.secantConstant (2*K) * r * spread q r +
        (4*r+r^2) * capMass q r := by
  let q := sectionQ i k s f p
  let r := radius p
  have hq : SectionLaw q := sectionQ_law i k s hf ho hp hk
  have hr : 0 < r := (radius_facts hp hp').1
  have hint := (sectionQ_squares i k s hf ho hp hp' hk).1
  have h := sectionQ_gain i k s hf ho hp hp' hk
  refine h.trans (add_le_add_left ?_ _)
  unfold spread
  rw [← integral_const_mul]
  apply integral_mono_ae (sectionQ_exterior_int i k s hf ho p) (hint.const_mul _)
  filter_upwards [hdepth,hprof] with u hd hu
  have hd0 : 0 ≤ missing q r u := integral_nonneg fun w => sub_nonneg.mpr (hq.le_one _ _)
  have hb : excess q r u + missing q r u ≤ K*r := by
    have hsum := hq.excess_eq hr.le u
    change 4 * missing q r u ≤ r / 2 at hd
    change marginal q u ≤ K*r at hu
    linarith
  exact fiber_moment hr hK hd0 hd hb (hq.nonneg u) (hq.le_one u)
    (trans_concave i k s hf ho hp hk u) (hq.fiber_int u) rfl rfl

theorem depth_small {d r D A : ℝ} (hp : 0 < p) (hr : p ≤ 2*r)
    (hd : d^2 ≤ 8*D) (hD : D ≤ 24*A) (hA : A ≤ H * p^3)
    (hs : 49152 * H * p ≤ 1) :
    4 * d ≤ r/2 := by
  have h1 : 256 * d^2 ≤ p^2 := by
    nlinarith only [hd,hD,hA,mul_le_mul_of_nonneg_right hs (sq_nonneg p)]
  have h2 : 16 * d ≤ p := le_of_sq_le_sq (by nlinarith) hp.le
  linarith

def sectionConstant (K : ℝ) := max 24 (max K (4 * VarianceIntegral.secantConstant (2*K)))

/-- Analytic information about the marginal on the central interval. -/
structure CentralBounds (q : ℝ → ℝ → ℝ) (p κ K H A : ℝ) : Prop where
  scalar : κ * innerMean q (radius p)^2 ≤ innerDeficit q (radius p)
  profile : A ≤ H * p^3 → discrepancy q (radius p) ≤ K * p * A
  high : A ≤ H * p^3 → ∀ᵐ u ∂volume.restrict (core (1-radius p)),
    marginal q u ≤ K * radius p

theorem assemble_section (hf : IsLaw f) (ho : OnCube f)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hk : Peak f p) (hκ : 0 < κ)
    (hpκ : p ≤ κ/108) (hK : 0 ≤ K) (hs : 49152 * H * p ≤ 1)
    (hb : CentralBounds (sectionQ i k s f p) p κ K H (loss f p i (i.succAbove k) s)) :
    SectionEstimates f p i (i.succAbove k) s (sectionQ i k s f p) (radius p)
      κ (sectionConstant K) H := by
  let q := sectionQ i k s f p
  let A := loss f p i (i.succAbove k) s
  let r := radius p
  have hp1 : p < 1 := by linarith
  obtain ⟨hr,hr',he⟩ := radius_facts hp hp1
  have hq := sectionQ_law i k s hf ho hp hk
  obtain ⟨hc,hd,hdis⟩ := sectionQ_distance i k s hf ho hp hp1 hk
  obtain ⟨hm,hD⟩ := sectionQ_inner_mass i k s hf ho hp hp1 hk
  obtain ⟨hB,hF⟩ := sectionQ_squares i k s hf ho hp hp1 hk
  have h1 := sectionQ_first i k s hf ho hp hp1 hk
  have h2 := sectionQ_second_loss i k s hf ho hp hp1 hk
  obtain ⟨_,hD',hm',hgap⟩ := section_size hp hp' rfl hq hD hm
  have ha := Interior.strips_loss hκ hp (le_min (by linarith) hpκ) hD' hm' hgap hb.scalar h1 h2
  have hl := (mul_nonneg hκ.le (sq_nonneg _)).trans hb.scalar
  have hDA : capMass q r ≤ 24 * A := by
    change (1/24:ℝ) * (capMass q r + p * innerDeficit q r) ≤ A at ha
    change 0 ≤ innerDeficit q r at hl
    linarith only [ha,mul_nonneg hp.le hl]
  have hA : 0 ≤ A := by linarith [cap_nonneg hq r]
  refine ⟨hq,hc,hd,hB,hF,hD,hm,h1,h2,hdis,hb.scalar,?_,?_⟩
  · intro h
    have hk' : K ≤ sectionConstant K := (le_max_left _ _).trans (le_max_right _ _)
    exact (hb.profile h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk' hp.le) hA)
  · intro h
    have hd' : ∀ᵐ u ∂volume.restrict (core (1-r)), 4 * missing q r u ≤ r/2 := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (core (1-r)) from measurableSet_Icc)]
        with u hu
      exact depth_small hp (by unfold r; nlinarith) (hq.depth hr'.le hc (abs_le.mpr hu)) hDA h hs
    have hk' : 4 * VarianceIntegral.secantConstant (2*K) ≤ sectionConstant K :=
      (le_max_right _ _).trans (le_max_right _ _)
    have he' := shifted_gain i k s hf ho hp hp1 hk hK hd' (hb.high h)
    have hsp : 0 ≤ spread q r := integral_nonneg fun _ => sq_nonneg _
    exact he'.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk' hr.le) hsp) _)

end PeakProof
end Diagonal
