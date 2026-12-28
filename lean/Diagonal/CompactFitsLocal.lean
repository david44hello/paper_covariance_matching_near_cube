-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsResidual
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {r x : ℝ}

/-- Squared distance from the affine approximation anchored at the
central sections. The last term is the fourth power of the *mean*
slope, not of the test slope. -/
theorem nonlinear_remainder (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (D : Family f i r R K h)
    (p : Shape (potential f i) d δ) (hr0 : 1/2 ≤ r) (hr : r < 1)
    (hcv : ConvexOn ℝ unit (potential f i)) (hx : x ∈ Icc (-r) r)
    (hh : Continuous h) (hH : 0 ≤ H) (ht : Taylor h H) :
    N (remainder (curve f i h) x)^2 ≤ 500000 * chordCost H C R K *
      (δ*(d+p.U x) + distance D.S.g 0 x ^ 4 + (N (tilt (curve f i id))^2)^2) := by
  let M := chordCost H C R K
  let Z := (N (tilt (curve f i id))^2)^2
  have hZ : 0 ≤ Z := sq_nonneg _
  have hM : 0 ≤ M := (lin_nn hK).trans (chord_ge _ _ _ _)
  have hd := p.d0
  have hδ := p.pos
  have h0 : (0:ℝ) ∈ half := ⟨by norm_num,by norm_num⟩
  have hsub : half ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hr0) hr0
  have hd' : d^2 ≤ δ*d := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [p.small,p.one]) hd
  have hlen {a b : ℝ} (ha : a ∈ half) (hb : b ∈ half) :
      distance D.S.g a b ^ 4 ≤ 1024*(δ*d) := by
    have h1 : min a b ∈ half := by
      rcases le_total a b with h|h
      · rwa [min_eq_left h]
      rwa [min_eq_right h]
    have h2 : max a b ∈ half := by
      rcases le_total a b with h|h
      · rwa [max_eq_right h]
      rwa [max_eq_left h]
    have h3 := center_length p hcv D.S.curve (D.sub (hsub h1)) (D.sub (hsub h2)) h1 h2
      min_le_max p.wide
    unfold distance
    linarith only [pow_le_pow_left₀ (sq_nonneg _) h3 2,hd']
  let E := δ*(d+p.U x) + distance D.S.g 0 x ^ 4 + Z
  have h1 : δ*d ≤ E := by
    unfold E
    linarith only [mul_nonneg hδ.le (p.nn x),hZ,show 0 ≤ distance D.S.g 0 x ^ 4 by positivity]
  have h2 : Z ≤ E := by
    unfold E
    have := p.nn x
    exact le_add_of_nonneg_left (by positivity)
  have he := (mul_nonneg hδ.le hd).trans h1
  refine (anchored (I := M*(1030*E)) (J := M*(2*E))
    (show x ∈ unit from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (curve_bdd (S := D.S) hr0 D.sub hh) ?_ ?_).trans ?_
  · intro v hv a ha b hb
    refine (nonlinear_dev hc hf ho hR hK D p hr0 hr (hsub ha) (hsub hb) hh hH ht hv).trans
      (mul_le_mul_of_nonneg_left ?_ hM)
    change δ*(d+p.U a+p.U b)+_+Z ≤ _
    linarith only [h1,h2,he,hlen ha hb,mul_le_mul_of_nonneg_left (p.inner _ ha) hδ.le,
      mul_le_mul_of_nonneg_left (p.inner _ hb) hδ.le]
  · intro v hv
    rw [dev_symm]
    refine (nonlinear_dev hc hf ho hR hK D p hr0 hr (hsub h0) hx hh hH ht hv).trans
      (mul_le_mul_of_nonneg_left ?_ hM)
    change δ*(d+p.U 0+p.U x)+_+Z ≤ _
    unfold E at *
    linarith only [h1,mul_le_mul_of_nonneg_left (p.inner _ h0) hδ.le]
  change _ ≤ 500000*M*E
  linarith only [mul_nonneg hM he]

def rowCost (H C R K : ℝ) := 500000 * chordCost H C R K * 5000000

theorem rowCost_pos (H C R : ℝ) (hK : 0 ≤ K) : 0 < rowCost H C R K := by
  unfold rowCost chordCost linCost
  positivity

theorem integral_cost (p : Shape (potential f i) d δ) {g : ℝ → ℝ} {S : Set ℝ}
    (hg : Curvature S (potential f i) g) (hs : Icc (-r) r ⊆ S) (hr : 0 ≤ r) (hr' : r < 1)
    (hcv : ConvexOn ℝ unit (potential f i)) {Z : ℝ} (hz : 0 ≤ Z) :
    IntegrableOn (fun x => δ*(d+p.U x)+distance g 0 x ^ 4 + Z) (Icc (-r) r) ∧
    (∫ x in Icc (-r) r, δ*(d+p.U x)+distance g 0 x ^ 4 + Z) ≤
      5000000*(δ*d+Z) := by
  obtain ⟨hi,hb⟩ := fourth_bound p hcv hg hs hr hr'
  have hd : IntegrableOn (fun _ => d) (Icc (-r) r) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hZ : IntegrableOn (fun _ => Z) (Icc (-r) r) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hx : IntegrableOn (fun x => d+p.U x) (Icc (-r) r) := hd.add p.int.integrableOn
  have hy : IntegrableOn (fun x => δ*(d+p.U x)+distance g 0 x ^ 4) (Icc (-r) r) :=
    (Integrable.const_mul hx _).add hi
  have h1 := (setIntegral_le_integral (s := Icc (-r) r) p.int
    (Eventually.of_forall p.nn)).trans p.bound
  refine ⟨hy.add hZ,?_⟩
  rw [integral_add hy hZ,integral_add (Integrable.const_mul hx _) hi,
    integral_const_mul,integral_add hd p.int.integrableOn,setIntegral_const,setIntegral_const,
    Real.volume_real_Icc_of_le (neg_le_self hr),smul_eq_mul,smul_eq_mul]
  have hδ := p.pos
  have hd' := p.d0
  have h2 : δ^2 ≤ δ := by nlinarith [p.one]
  linarith only [hb,mul_le_mul_of_nonneg_left h1 hδ.le,mul_le_mul_of_nonneg_right h2 hd',
    mul_le_mul_of_nonneg_right hr'.le (mul_nonneg hδ.le hd'),
    mul_le_mul_of_nonneg_right hr'.le hz,hz,mul_nonneg hδ.le hd']

end Diagonal.CompactFits

