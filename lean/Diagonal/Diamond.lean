-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.SectionDepth
public import Diagonal.Angle
public import Diagonal.Peak
public import Diagonal.StripReduction

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
variable {n : ℕ} {f : Density n} {q : ℝ → ℝ → ℝ} {p r K C κ : ℝ}
variable {i j : Fin n} {s : Bool}

def innerMass (q : ℝ → ℝ → ℝ) (r : ℝ) := ∫ u in core (1-r), marginal q u
def innerMean (q : ℝ → ℝ → ℝ) (r : ℝ) :=
  (∫ u in core (1-r), u * marginal q u) / ((1-r) * innerMass q r)
def innerDeficit (q : ℝ → ℝ → ℝ) (r : ℝ) :=
  1 - 3 * ((∫ u in core (1-r), u ^ 2 * marginal q u) /
    ((1-r) ^ 2 * innerMass q r) - innerMean q r ^ 2)
def spread (q : ℝ → ℝ → ℝ) (r : ℝ) :=
  ∫ u in core (1-r), (excess q r u + missing q r u) ^ 2
def discrepancy (q : ℝ → ℝ → ℝ) (r : ℝ) :=
  ∫ u in core (1-r), (marginal q u - 2*r) ^ 2
def avgMean (f : Density n) (i j : Fin n) (s : Bool) :=
  (mean f i - (if s then mean f j else -mean f j)) / 2

/-- Section identities and local estimates used below. The scalar estimate,
the interior profile estimate and the integrated transverse estimate are
distinct inputs. In the last two estimates H is the threshold for small loss. -/
structure SectionEstimates (f : Density n) (p : ℝ) (i j : Fin n) (s : Bool)
    (q : ℝ → ℝ → ℝ) (r κ K H : ℝ) : Prop where
  law : SectionLaw q
  cap_int : IntegrableOn (capLine q r) (core r)
  miss_int : IntegrableOn (missing q r) (core (1-r))
  spread_int : IntegrableOn (fun u => (excess q r u + missing q r u) ^ 2) (core (1-r))
  profile_int : IntegrableOn (fun u => (marginal q u - 2*r) ^ 2) (core (1-r))
  cap_upper : capMass q r ≤ 2*r^2
  mass : innerMass q r = 4*r*(1-r) + capMass q r
  first : |innerMass q r * (1-r) * innerMean q r - 2*p*avgMean f i j s| ≤ capMass q r
  second : innerMass q r * (1-r)^2 * innerDeficit q r / 3 +
    (2*(1-r)^2 / 3) * capMass q r - innerMass q r * (1-r)^2 * innerMean q r ^ 2 +
    2*p*avgMean f i j s ^ 2 ≤ loss f p i j s
  distance : 2*p*tv f (uniform (strip p i j s)) =
    capMass q r + ∫ u in core (1-r), missing q r u
  scalar : κ * innerMean q r ^ 2 ≤ innerDeficit q r
  profile : loss f p i j s ≤ H * p ^ 3 →
    discrepancy q r ≤ K * p * loss f p i j s
  secants : loss f p i j s ≤ H * p ^ 3 →
    gain f p i j s ≤ K * r * spread q r + (4*r+r^2) * capMass q r

theorem cap_nonneg (h : SectionLaw q) (r : ℝ) : 0 ≤ capMass q r :=
  integral_nonneg fun w => add_nonneg
    (integral_nonneg fun x => sub_nonneg.mpr (h.le_one x w))
    (integral_nonneg fun x => sub_nonneg.mpr (h.le_one x w))

theorem section_size (hp : 0 < p) (hp' : p ≤ 1/2) (hr : r = radius p)
    (h : SectionLaw q) (hd : capMass q r ≤ 2*r^2)
    (hm : innerMass q r = 4*r*(1-r) + capMass q r) :
    r ≤ p ∧ capMass q r ∈ Icc 0 (2*p^2) ∧
      innerMass q r ∈ Icc p (2*p) ∧ 2*p - innerMass q r ≤ 2*p^2 := by
  subst r
  obtain ⟨hr,hr',he⟩ := StripProof.radius_facts hp (by linarith)
  have hx : radius p ≤ p := by nlinarith
  have hsq := pow_le_pow_left₀ hr.le hx 2
  have hn := cap_nonneg h (radius p)
  exact ⟨hx, ⟨hn, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

theorem dist_le_model (f : Density n) (p : ℝ) (hij : i ≠ j) (s : Bool) :
    deltaDist f p ≤ tv f (uniform (strip p i j s)) := by
  unfold deltaDist
  exact ciInf_le (show BddBelow (range fun a : StripProof.Index n =>
    tv f (uniform (strip p a.val.1 a.val.2.1 a.val.2.2))) from
      ⟨0, by rintro _ ⟨a,rfl⟩; exact tv_nonneg _ _⟩) ⟨(i,j,s),hij⟩

theorem spill_cost {A B D R : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hr1 : r < 1) (hK : 24 ≤ K) (hd : 0 ≤ D) (hDA : D ≤ 24*A)
    (hb : B ≤ 81*K*A) (hg : R ≤ K*r*B + (4*r+r^2)*D) :
    R ≤ (81 * K^2 + 120) * p * A := by
  have ha : 0 ≤ A := by linarith
  have hK' : 0 ≤ K := by linarith
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ K*r by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show 4*r+r^2 ≤ 5*r by nlinarith) hd
  have h3 := mul_le_mul_of_nonneg_left hDA (show 0 ≤ 5*r by positivity)
  have h4 := mul_le_mul_of_nonneg_right hrp (show 0 ≤ (81*K^2+120)*A by positivity)
  linarith only [hg,h1,h2,h3,h4]

theorem section_control {H : ℝ} (hn : 2 ≤ n) (hf : IsLaw f) (hij : i ≠ j)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hκ : 0 < κ) (hsmall : p ≤ κ / 108)
    (hK : 24 ≤ K) (h : SectionEstimates f p i j s q (radius p) κ K H) :
    p ^ 2 * deltaDist f p ^ 2 ≤ 300 * loss f p i j s ∧
    (loss f p i j s ≤ H * p ^ 3 →
      gain f p i j s ≤ (81 * K ^ 2 + 120) * p * loss f p i j s) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨hr,hr',_⟩ := StripProof.radius_facts hp hp1
  have hl := h.law
  obtain ⟨hrp,hd,hm,hgap⟩ := section_size hp hp' rfl hl h.cap_upper h.mass
  have hA := Interior.strips_loss hκ hp (le_min (by linarith) hsmall)
    hd hm hgap h.scalar h.first h.second
  have hlam : 0 ≤ innerDeficit q (radius p) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans h.scalar
  have hDA : capMass q (radius p) ≤ 24 * loss f p i j s := by
    linarith only [hA, mul_nonneg hp.le hlam]
  have ha : 0 ≤ loss f p i j s := by linarith [hd.1]
  have hb := sub_nonneg.mpr hr'.le
  have hb' := sub_le_self (1:ℝ) hr.le
  have hdepth : ∀ᵐ u ∂volume.restrict (core (1-radius p)),
      missing q (radius p) u ^ 2 ≤ 8 * capMass q (radius p) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (core (1-radius p)) from
      measurableSet_Icc)] with u hu
    exact hl.depth hr'.le h.cap_int (abs_le.mpr hu)
  constructor
  · have ht := (mul_le_mul_of_nonneg_left (dist_le_model f p hij s)
      (show 0 ≤ 2 * p by positivity)).trans_eq h.distance
    have hd2 : capMass q (radius p) ≤ 2 := by nlinarith [hd.2]
    have htv := Spill.delta_sq_le_loss h.miss_int hb hb' hp.le
      (dist_bounds hn hf hp hp1).1 hd.1 hd2 hDA hdepth ht
    norm_num at htv
    linarith only [htv]
  · intro hsmallA
    have hdK := hDA.trans (mul_le_mul_of_nonneg_right hK ha)
    have he (u : ℝ) : 0 ≤ excess q (radius p) u :=
      integral_nonneg (hl.nonneg u)
    have hm' (u : ℝ) : 0 ≤ missing q (radius p) u :=
      integral_nonneg fun w => sub_nonneg.mpr (hl.le_one u w)
    have hbnd := Spill.stripspill hb hb' hp1.le hd.1 hdK h.spread_int
      (ae_of_all _ he) (ae_of_all _ hm') hdepth (ae_of_all _ (hl.excess_eq hr.le))
      h.profile_int.aestronglyMeasurable (h.profile hsmallA)
    exact spill_cost hr hrp hr' hK hd.1 hDA hbnd (h.secants hsmallA)

end PeakProof
end Diagonal
