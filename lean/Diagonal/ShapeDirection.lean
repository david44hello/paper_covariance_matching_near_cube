-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.RowShape
public import Diagonal.OmittedMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape
open Transition
variable {n : ℕ} {f : Density n} {D : Sq n}

theorem unit_test (X : Sq n) {u : V n} (hu : ∑ i, u i ^ 2 = 1) :
    |u ⬝ᵥ (X *ᵥ u)| ≤ ‖X‖ := by
  have h := RankOne.bilinear_le X u u
  rw [hu,mul_one,Real.sqrt_one,mul_one] at h
  change _ ≤ Match.frob X at h
  rw [Correction.mv_frob] at h
  simpa only [dotProduct,mulVec,Finset.mul_sum,mul_assoc] using h

def Good (f : Density n) (D : Sq n) :=
  D.PosSemidef ∧ D.trace ≤ 1 ∧ (∀ i, 2 * Real.log (1 / tv f (cube n)) * D i i ≤ 3) ∧
    ‖(3:ℝ) • cov f - 1 + (2 * entropyScale (tv f (cube n))) • D‖ ≤
      entropyScale (tv f (cube n)) * Prediction.error (tv f (cube n))

variable {F : Family} {A : Basis} {b : ℝ}

theorem exist_good (hf : Regime F b) (ha : Near F A) :
    ∃ D : Envelope.Matrices, ∀ᶠ n in atTop, Good (reframe F A n) (D n) := by
  classical
  obtain ⟨hsmall,hg⟩ := near_law hf ha
  have he : ∀ᶠ n in atTop, ∃ D, Good (reframe F A n) D := by
    filter_upwards [hf.1,hg,hsmall.1,hsmall.2.eventually_lt_const Match.Shells.params.posD]
      with n hn hgn hs hd
    exact Prediction.approximate hgn.1 (Match.map_centered (A n) hn.1 hn.2.1) hs.1 hs.2 hd
  refine ⟨fun n => if h : ∃ D, Good (reframe F A n) D then h.choose else 0,?_⟩
  filter_upwards [he] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem transfer (h : Good f D) (ht : tv f (cube n) ∈ Ioo (0:ℝ) 1)
    {u : V n} (hu : ∑ i, u i ^ 2 = 1) :
    |(1 - 3*projVar f u) / (2*entropyScale (tv f (cube n))) - u ⬝ᵥ (D *ᵥ u)| ≤
      Prediction.error (tv f (cube n)) / 2 := by
  let v := entropyScale (tv f (cube n))
  have hv : 0 < v := mul_pos ht.1 (Real.log_pos (one_lt_one_div ht.1 ht.2))
  have hh := (unit_test _ hu).trans h.2.2.2
  have hq : u ⬝ᵥ (cov f *ᵥ u) = projVar f u := by
    simp only [projVar,dotProduct,mulVec,Finset.mul_sum,mul_assoc]
  have h1 : u ⬝ᵥ u = 1 := by simpa [dotProduct,pow_two] using hu
  rw [add_mulVec,sub_mulVec,one_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,hq,h1] at hh
  simp only [smul_eq_mul] at hh
  change |(1 - 3*projVar f u) / (2*v) - _| ≤ _
  rw [div_sub' (by positivity : 2*v ≠ 0),abs_div,abs_of_pos (by positivity : 0 < 2*v),div_le_iff₀
    (by positivity)]
  have hneg : 1 - 3 * projVar f u - 2 * v * (u ⬝ᵥ (D *ᵥ u)) =
      -(3*projVar f u - 1 + 2*v*(u ⬝ᵥ (D *ᵥ u))) := by ring
  rw [hneg,abs_neg]
  exact hh.trans_eq (by unfold v; ring)

def NearSign (D : Sq n) (δ : ℝ) :=
  ∃ u : V n, Signed u ∧ 1-δ ≤ u ⬝ᵥ (D *ᵥ u)

def Large (D : Envelope.Matrices) := ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, NearSign (D n) δ

theorem to_loss {D : Envelope.Matrices} (ha : small (eta F))
    (hd : ∀ᶠ n in atTop, Good (F n) (D n)) (hh : Large D) :
    ∃ u : ∀ n, V n, (∀ᶠ n in atTop, Signed (u n)) ∧ diagonalLoss F u := by
  classical
  let e := fun i : ℕ => 1/((i:ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj,h⟩ := Envelope.slow_choice (P := fun i n => NearSign (D n) (e i))
    (fun i => hh _ (by unfold e; positivity))
  let u := fun n => if hi : NearSign (D n) (e (j n)) then hi.choose else 0
  have hu : ∀ᶠ n in atTop, Signed (u n) ∧ 1-e (j n) ≤ u n ⬝ᵥ (D n *ᵥ u n) := by
    filter_upwards [h] with n hn
    unfold u
    rw [dite_eq_left hn]
    exact hn.choose_spec
  refine ⟨u,hu.mono fun _ h => h.1,?_⟩
  have hr := (Prediction.error_limit ha).div_const 2
  rw [zero_div] at hr
  have hl := ((he.comp hj).const_sub 1).sub hr
  have ht := hr.const_add 1
  rw [sub_zero,sub_zero] at hl
  rw [add_zero] at ht
  have hb : ∀ᶠ n in atTop,
      let x := (1 - 3*projVar (F n) (u n)) / (2*entropyScale (eta F n))
      let r := Prediction.error (eta F n) / 2
      1 - e (j n) - r ≤ x ∧ x ≤ 1 + r := by
    filter_upwards [hu,hd,ha.1,eventually_gt_atTop 0] with n hn hD hη hn'
    have hi := signed_sq hn.1 hn'
    have hu' := (le_abs_self _).trans ((unit_test (D n) hi).trans
      ((Envelope.frob_le_trace hD.1).trans hD.2.1))
    have htr := abs_le.mp (transfer hD hη hi)
    dsimp only [eta]
    constructor <;> linarith only [htr.1,htr.2,hn.2,hu']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Diagonal.Shape
