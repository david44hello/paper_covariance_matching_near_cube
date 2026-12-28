-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsLength
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {V g : ℝ → ℝ} {I : Set ℝ} {r : ℝ}

/-- Symmetric distance to zero and the potential heights just outside
the current chord. -/
def fourth (g : ℝ → ℝ) (t : ℝ) := distance g 0 t ^ 4 + distance g 0 (-t) ^ 4

def pay (p : Shape V d δ) (t : ℝ) :=
  d + p.U ((1+t)/2) + p.U ((-1-t)/2)

theorem dist_nn (g : ℝ → ℝ) (x y : ℝ) : 0 ≤ distance g x y :=
  integral_nonneg (speed_nonneg _)

theorem pow_split {x y z : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (_hz : 0 ≤ z) (h : x ≤ y+z) :
    x^4 ≤ (3/2)*y^4 + 20000*z^4 := by
  rcases le_total z (y/10) with h₁|h₁
  · have hh := pow_le_pow_left₀ hx (show x ≤ 11/10*y by linarith) 4
    linarith only [hh,show 0 ≤ y^4 by positivity,show 0 ≤ z^4 by positivity]
  have hh := pow_le_pow_left₀ hx (show x ≤ 11*z by linarith) 4
  linarith only [hh,show 0 ≤ y^4 by positivity,show 0 ≤ z^4 by positivity]

theorem triangle (hg : Curvature I V g) {x y z : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    distance g x z ≤ distance g x y + distance g y z := by
  have hi (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
      IntervalIntegrable (speed g) volume a b := by
    rcases le_total a b with h | h
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (ac_mass hg ha hb h).1
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (ac_mass hg hb ha h).1).symm
  rw [dist_eq,dist_eq,dist_eq,← intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ hx hy) (hi _ _ hy hz)]
  exact abs_add_le _ _

theorem dyadic (p : Shape V d δ) (h : ConvexOn ℝ unit V)
    (hg : Curvature I V g) (hsub : Icc (-r) r ⊆ I) (hr : r < 1)
    {t : ℝ} (ht : t ∈ Icc 0 r) :
    fourth g t ≤ 3/2 * (Icc 0 r).indicator (fourth g) (2*t-1) +
      200000 * δ^2 * pay p t := by
  have h0 := ht.1
  have h1 := ht.2.trans_lt hr
  have ha := hsub (show t ∈ Icc (-r) r from ⟨by linarith [ht.2],ht.2⟩)
  have hb := hsub (show -t ∈ Icc (-r) r from ⟨by linarith [ht.2],by linarith [ht.2]⟩)
  have hc := hsub (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith [ht.2],by linarith [ht.2]⟩)
  have hp : d ≤ pay p t := by unfold pay; linarith [p.nn ((1+t)/2),p.nn ((-1-t)/2)]
  have hn := (p.d0.trans hp)
  have hl : (-1-t)/2 ∈ unit := ⟨by linarith,by linarith⟩
  have hu : (1+t)/2 ∈ unit := ⟨by linarith,by linarith⟩
  have hq : pay p t ≤ δ^2 := by
    unfold pay
    linarith only [p.small,p.sup _ hl,p.sup _ hu,sq_nonneg δ]
  have aux (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
      (hlo : -t ≤ a) (hhi : b ≤ t) (hw : b-a ≤ 1-t) :
      pathLength a b g ^ 4 ≤ 4 * δ^2 * pay p t := by
    have hs := local_sq p h hg ha hb hl hu (by linarith) hab (by linarith)
      (by linarith) (by linarith)
    have hpp : pathLength a b g ^ 2 ≤ 2 * pay p t := by
      unfold pay; linarith only [hs,p.d0]
    linarith only [mul_le_mul (hpp.trans (mul_le_mul_of_nonneg_left hq
      (show (0:ℝ) ≤ 2 by norm_num))) hpp (sq_nonneg _) (by positivity)]
  rcases lt_or_ge t (1/2) with hsmall|hlarge
  · have h2 := aux 0 t hc ha h0 (by linarith) le_rfl (by linarith)
    have h3 := aux (-t) 0 hb hc (by linarith) le_rfl h0 (by linarith)
    have h4 : (Icc 0 r).indicator (fourth g) (2*t-1) = 0 :=
      indicator_of_notMem (by intro h; linarith [h.1]) _
    rw [h4,fourth,distance,distance,min_eq_left h0,max_eq_right h0,
      min_eq_right (by linarith : -t ≤ 0),max_eq_left (by linarith : -t ≤ 0)]
    linarith only [h2,h3,mul_nonneg (sq_nonneg δ) hn]
  let u := 2*t-1
  have hu0 : 0 ≤ u := by unfold u; linarith
  have hut : u ≤ t := by unfold u; linarith
  have ha' := hsub (show u ∈ Icc (-r) r from ⟨by linarith [ht.2],hut.trans ht.2⟩)
  have hb' := hsub (show -u ∈ Icc (-r) r from ⟨by linarith [ht.2],by linarith [ht.2]⟩)
  have h2 := aux u t ha' ha hut (by linarith) le_rfl (by unfold u; linarith)
  have h3 := aux (-t) (-u) hb hb' (by linarith) le_rfl (by linarith) (by unfold u; linarith)
  have h4 := pow_split (dist_nn _ _ _) (dist_nn _ _ _) (dist_nn _ _ _) (triangle hg hc ha' ha)
  have h5 := pow_split (dist_nn _ _ _) (dist_nn _ _ _) (dist_nn _ _ _) (triangle hg hc hb' hb)
  rw [show distance g u t = pathLength u t g by rw [distance,min_eq_left hut,max_eq_right hut]] at h4
  rw [show distance g (-u) (-t) = pathLength (-t) (-u) g by
    rw [distance,min_eq_right (neg_le_neg hut),max_eq_left (neg_le_neg hut)]] at h5
  rw [indicator_of_mem (show 2*t-1 ∈ Icc 0 r from ⟨hu0,hut.trans ht.2⟩)]
  change fourth g t ≤ 3/2 * fourth g u + _
  unfold fourth
  linarith only [h2,h3,h4,h5,mul_nonneg (sq_nonneg δ) hn]

end Diagonal.CompactFits

