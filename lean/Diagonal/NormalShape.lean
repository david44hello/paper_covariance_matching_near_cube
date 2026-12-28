-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.NormalShapeRows
public import Diagonal.NormalShapeTangent

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape
open GaussianRows Envelope

namespace NormalShape

theorem optimize {d E c : ℝ} (hd : 0 ≤ d) (hE : 0 < E)
    (h : ∀ r : ℝ, 0 ≤ r → r*d ≤ c + r^2 * (2*E)) :
    d^2 ≤ 8*E*c := by
  let r := d / (4*E)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : 4*E*r = d := mul_div_cancel₀ _ (by positivity)
  have hi := h r hr
  rw [← he] at hi ⊢
  linear_combination 8*E * hi

end NormalShape

open NormalShape

/-- A dimension-free quadratic estimate for the weighted row deficit in
the initial parameter range, including compressed block models. -/
theorem size_gap {b : ℝ} (hb : 0 < b)
    (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    {k : ℕ} (hk : 0 < k) (p : V k) (C : Sq k)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) (hC : C.PosSemidef) (htr : C.trace ≤ 1) :
    let t := b / (2 * Real.sqrt 3)
    (t * mStar 0 * (1 - size p C))^2 ≤ 8 * Real.exp (t^2/2) * (payoff b p C - Phi b) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have hsize : size p C ≤ 1 :=
    (le_of_sq_le_sq (size_sq hp hs C) (norm_nonneg _)).trans ((frob_le_trace hC).trans htr)
  obtain ⟨U,w,hU,hu,he,hw,ht'⟩ := psd_eigenbasis hC
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ w ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hY := tilted_bound (u := Uᵀ) a ht.le hm hp hs hw
    (fun j => ha j (Finset.mem_univ j)) (ht'.le.trans htr) (col_sq hu)
  have hmean := mean_bound a p hU he
  have hc : Continuous (R p w Uᵀ) := by unfold R; fun_prop
  refine optimize (mul_nonneg (mul_nonneg ht.le mStar_pos.le) (sub_nonneg.mpr hsize))
    (Real.exp_pos _) ?_
  intro r hr
  have hg := mean_gap a hb.le hr hc (R_integrable _ _ _) (by intro g; unfold R; positivity) hY
  dsimp only at hg
  rw [rotated_payoff b p hU he] at hg
  change r * t * (mStar 0 - ∫ g, R p w Uᵀ g ∂normalVec k) ≤
    payoff b p C - Phi b + r^2 * (2 * Real.exp (t^2/2)) at hg
  linarith only [hg, mul_le_mul_of_nonneg_left hmean (mul_nonneg hr ht.le)]

/-- Near-minimal Gaussian payoff forces near-maximal weighted row size. -/
theorem near_size {b : ℝ} (hb : 0 < b) (hm : mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : ℕ}, 0 < k → ∀ (p : V k) (C : Sq k), (∀ i, 0 ≤ p i) →
      (∑ i, p i) ≤ 1 → C.PosSemidef → C.trace ≤ 1 → payoff b p C ≤ Phi b + ε →
      1 - δ ≤ size p C := by
  let t := b / (2 * Real.sqrt 3)
  have ht : 0 < t := by unfold t; positivity
  have htm := mul_pos ht mStar_pos
  let K := 8 * Real.exp (t^2/2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(t * mStar 0 * δ)^2 / K, by positivity, ?_⟩
  intro k hk p C hp hs hC htr h
  have hg : (t * mStar 0 * (1-size p C))^2 ≤ K * (payoff b p C - Phi b) :=
    size_gap hb hm hk p C hp hs hC htr
  have hu : payoff b p C - Phi b ≤ (t * mStar 0 * δ)^2 / K := by linarith only [h]
  have hd := hg.trans ((mul_le_mul_of_nonneg_left hu hK.le).trans_eq
    (mul_div_cancel₀ _ hK.ne'))
  have hl := le_of_mul_le_mul_left (le_of_sq_le_sq hd (mul_pos htm hδ).le) htm
  linarith only [hl]

end Diagonal.Shape
