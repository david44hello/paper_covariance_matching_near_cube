-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsChords
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {x y r : ℝ}

def linCost (K : ℝ) := 2000 * (1 + 2*K)
def chordCost (H C R K : ℝ) :=
  linCost K + 6 * H^2 * ((C*R)^2 + 144 + (6 * linCost K)^2)

theorem lin_nn (hK : 0 ≤ K) : 0 ≤ linCost K := by unfold linCost; positivity

theorem chord_ge (H C R K : ℝ) : linCost K ≤ chordCost H C R K :=
  le_add_of_nonneg_right (by positivity)

theorem linear_remainder (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (D : Family f i r R K h)
    (p : Shape (potential f i) d δ) (hr0 : 1/2 ≤ r) (hr : r < 1)
    (hx : x ∈ Icc (-r) r) :
    N (remainder (curve f i id) x)^2 ≤ linCost K * δ * (d + p.U x) := by
  have hδ := p.pos
  have hd := p.d0
  have h0 : (0:ℝ) ∈ half := ⟨by norm_num,by norm_num⟩
  have ht : half ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hr0) hr0
  let L := 2*((1+2*K)*δ)
  have hl : 0 ≤ L := by unfold L; positivity
  have h1 (t u : ℝ) (ha : t ∈ Icc (-r) r) (hb : u ∈ Icc (-r) r) (v : V n) (hv : N v ≤ 1) :
      dev (curve f i id) v t u ^ 2 ≤ L * (p.U t+p.U u) := by
    have h2 := direct hc hf ho hR hK D.S p hr D.sub ha hb continuous_id le_rfl
      affine_test D.linear hv
    unfold L
    linarith only [h2]
  refine (anchored (I := L*(d+d)) (J := L*(p.U x+d))
    (show x ∈ unit from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (curve_bdd (S := D.S) hr0 D.sub continuous_id) ?_ ?_).trans ?_
  · intro v hv t ha u hb
    exact (h1 t u (ht ha) (ht hb) v hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add (p.inner _ ha) (p.inner _ hb)) hl)
  · intro v hv
    exact (h1 x _ hx (ht h0) v hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (p.inner _ h0)) hl)
  have h2 := mul_nonneg hl hd
  have h3 := mul_nonneg hl (p.nn x)
  unfold L at *
  unfold linCost
  linarith only [h2,h3]

theorem charge_sq {U S q t a b : ℝ} (hu : 0 ≤ U) (hu' : U ≤ 1)
    (h : q ≤ a * t^2 + 12*S + b*U) (hq : 0 ≤ q) :
    q^2 ≤ 3*(a^2 + 144 + b^2)*(U+t^4+S^2) := by
  have h1 := pow_le_pow_left₀ hq h 2
  have h2 : (a*t^2+12*S+b*U)^2 ≤ 3*((a*t^2)^2+(12*S)^2+(b*U)^2) := by
    linarith only [sq_nonneg (a*t^2-12*S),sq_nonneg (a*t^2-b*U),sq_nonneg (12*S-b*U)]
  have h3 : (b*U)^2 ≤ b^2 * U := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (show U^2 ≤ U by nlinarith) (sq_nonneg _)
  linarith only [h1,h2,h3,mul_nonneg (sq_nonneg a) (show 0 ≤ U+S^2 by positivity),
    mul_nonneg (sq_nonneg b) (show 0 ≤ t^4+S^2 by positivity),hu,show 0 ≤ t^4 by positivity]

theorem nonlinear_dev (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (D : Family f i r R K h)
    (p : Shape (potential f i) d δ) (hr0 : 1/2 ≤ r) (hr : r < 1)
    (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r)
    (hh : Continuous h) (hH : 0 ≤ H) (ht : Taylor h H) {v : V n} (hv : N v ≤ 1) :
    dev (curve f i h) v x y ^ 2 ≤ chordCost H C R K *
      (δ*(d+p.U x+p.U y) + distance D.S.g x y ^ 4 + (N (tilt (curve f i id))^2)^2) := by
  have hδ := p.pos
  have hd := p.d0
  have hC := hc.large
  have hxy : x ∈ unit := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyy : y ∈ unit := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  let G := curve f i id
  let w := δ*(d+p.U x+p.U y)
  have hu := p.nn x
  have hu' := p.nn y
  have hw : 0 ≤ w := by unfold w; positivity
  have hw1 : w ≤ 1 := (mul_le_of_le_one_left (show 0 ≤ d+p.U x+p.U y by positivity) p.one).trans
    (by linarith [p.sup x hxy,p.sup y hyy,p.small,pow_le_one₀ hδ.le p.one (n := 2)])
  have hD := lin_nn hK
  have hl := mul_nonneg hD hδ.le
  have hgap : N (G x - G y)^2 ≤ 12 * N (tilt G)^2 + (6*linCost K)*w := by
    unfold G w
    linarith only [gap_vector (G := curve f i id) hxy hyy,
      linear_remainder hc hf ho hR hK D p hr0 hr hx,
      linear_remainder hc hf ho hR hK D p hr0 hr hy,
      mul_nonneg hl hu,mul_nonneg hl hu']
  let W := w + distance D.S.g x y ^ 4 + (N (tilt G)^2)^2
  have hcost := charge_sq (S := N (tilt G)^2) (q := charge f i D.S.g C R x y)
    (a := C*R) (b := 6*linCost K) (t := distance D.S.g x y) hw hw1
    (by unfold charge G; linarith only [hgap]) (by unfold charge; positivity)
  have hbase : 2*((1+2*K)*δ*(p.U x+p.U y)) ≤ linCost K * W := by
    have hq : δ*(p.U x+p.U y) ≤ W := by
      unfold W w
      linarith only [mul_nonneg hδ.le hd,show 0 ≤ distance D.S.g x y ^ 4 by positivity,
        sq_nonneg (N (tilt G)^2)]
    have hm : 0 ≤ W := by unfold W; positivity
    have hl' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1+2*K by positivity)
    unfold linCost
    linarith only [hl',mul_nonneg (show 0 ≤ 1+2*K by positivity) hm]
  refine (direct hc hf ho hR hK D.S p hr D.sub hx hy hh hH ht D.test hv).trans ?_
  change _ ≤ chordCost H C R K * W
  unfold chordCost
  rw [add_mul _ _ W]
  refine add_le_add hbase ?_
  unfold W
  unfold G
  unfold G at hcost
  linarith only [mul_le_mul_of_nonneg_left hcost (sq_nonneg H)]

end Diagonal.CompactFits

