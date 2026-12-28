-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBlocks
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

variable {n k : ℕ} {b : ℝ}

theorem cube_test {g : Density n} (hg : Continuous g) :
    Integrable (fun x => cube n x * g x) := by
  have hi : IntegrableOn (fun x => (volume.real (Q n))⁻¹ * g x) (Q n) :=
    (continuous_const.mul hg).continuousOn.integrableOn_compact (Q_body n).1
  convert! hi.integrable_indicator (Q_body n).1.measurableSet using 1
  funext x
  by_cases hx : x ∈ Q n <;> simp [cube, uniform, hx]

@[fun_prop] theorem shifts_cont (R : Sq n) : Continuous (shifts R) := by
  have hc := mulVec_cont R
  unfold shifts
  fun_prop

theorem shift_loss {x y : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x / 2) ≤ Real.exp (-y / 2) + |y - x| := by
  have he := Real.add_one_le_exp ((x-y)/2)
  have hp := Real.exp_pos (-x/2)
  have h₁ : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left he hp.le
  rw [← Real.exp_add, show -x/2 + (x-y)/2 = -y/2 by ring] at h₂
  have h₃ := mul_le_of_le_one_left (abs_nonneg (y-x)) h₁
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (y-x)) hp.le, abs_nonneg (y-x)]

theorem shift_compare (R L : Sq n) :
    shiftMean L ≤ shiftMean R + ∫ x, cube n x * |shifts R x - shifts L x| := by
  have hi (P : Sq n) := cube_test (g := fun x => Real.exp (-shifts P x / 2)) (by fun_prop)
  have hj := cube_test (g := fun x => |shifts R x - shifts L x|) (by fun_prop)
  unfold shiftMean
  rw [← integral_add (hi R) hj]
  refine integral_mono (hi L) ((hi R).add hj) (fun x => ?_)
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (shift_loss (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    ((cube_isLaw n).nonneg x)

variable {f : Laws} {T : Bases} {D : Matrices}

theorem lower_for_blocks (hcross : Crossings) (hrot : Rotations b) (hclt : BlockCLT b)
    (hf : Regime f b) (ha : Approx b f T D) {N : Dims} (hN : Goes N)
    {B : ∀ i, Blocks (N i) k} {q : V k} {C : Sq k} {ε a : ℝ} (he : 0 ≤ ε)
    (hq : ∀ j, 0 < q j) (hC : C.PosSemidef) (ht : C.trace ≤ 1)
    (hfit : Fits (N := N) D B q C ε)
    (hlim : Tendsto (fun i => best (f (N i)) (T (N i))) atTop (𝓝 a)) :
    F b q C ≤ a + 10 * b * ε := by
  refine ciSup_le fun W => ?_
  obtain ⟨A, hmatch, hreg, hcost⟩ := hrot f T D hf ha N hN k B q C ε he hq hC ht hfit W
  have hcount := hcross N hN (fun i => T (N i)) A (fun _ => Finset.univ) hreg
  have hmean := hclt N hN k B q (C + W.val) hq hfit.1
  by_contra! h
  let δ := (payoff b q (C + W.val) - (a + 10 * b * ε)) / 5
  have hp : 0 < δ := by unfold δ; linarith
  obtain ⟨i, hm, hc, hx, hl, hu⟩ := (hmatch.and ((hcount δ hp).and ((hcost δ hp).and
    ((hmean.eventually (lt_mem_nhds (sub_lt_self _ hp))).and
      (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hp))))))).exists
  have hhit := hit_le_best (T (N i)) (⟨A i, hm⟩ : Choice (f (N i)))
  have hsc := (shift_compare (erase (perturb (T (N i)) (A i)) Finset.univ)
    ((-b / Real.sqrt (N i)) • (B i).lift (C + W.val))).trans (add_le_add (hc.2 rfl) hx)
  dsimp only at hhit hl hu
  unfold δ at *
  linarith

theorem dc_range {g : Density n} (hg : IsLaw g) : 1 - dc g ∈ Icc (0 : ℝ) 1 := by
  let _ := hg.hasMatch
  obtain ⟨A⟩ := hg.hasMatch
  have h₀ : 0 ≤ dc g := le_ciInf fun _ => tv_nonneg _ _
  have h₁ : dc g ≤ tv g (reference A.val) :=
    ciInf_le (f := fun A : Choice g => tv g (reference A.val))
      ⟨0, by rintro _ ⟨a,rfl⟩; exact tv_nonneg _ _⟩ A
  exact ⟨sub_nonneg.mpr (h₁.trans (tv_le_one hg (reference_isLaw A.val))), sub_le_self _ h₀⟩

theorem best_along (hf : Regime f b) (hb : 0 < b) (ha : Approx b f T D)
    {N : Dims} (hN : Goes N) {a : ℝ}
    (ht : Tendsto (fun i => 1 - dc (f (N i))) atTop (𝓝 a)) :
    Tendsto (fun i => best (f (N i)) (T (N i))) atTop (𝓝 a) := by
  simpa [Function.comp_def] using ht.sub ((comparison hf hb ha).1.comp hN)

/-- The universal half of Theorem 16.1. Only the covariance cutoff is
needed for the distance/escape conclusion. -/
theorem universal (hb : 0 < b) (hf : Regime f b)
    (hcut : ∀ T : Bases,
      Tendsto (fun n => tv (f n) (reference (T n)) / d (f n)) atTop (𝓝 1) →
      Cutoff b (fun n => normalizedCov (f n) (T n)))
    (hcompress : Compression) (hcross : Crossings) (hrot : Rotations b)
    (hclt : BlockCLT b) :
    Tendsto (fun n => dc (f n) - ec (f n)) atTop (𝓝 0) ∧
    Psi b ≤ liminf (fun n => 1 - dc (f n)) atTop := by
  obtain ⟨T, hT, hclose⟩ := near_reference hf
  obtain ⟨D, hD⟩ := expansion_of_cutoff hb (hcut T hT)
  have ha : Approx b f T D := ⟨hclose, hD⟩
  refine ⟨(comparison hf hb ha).2, ?_⟩
  have hbounds := hf.1.mono fun _ hn => dc_range hn.1
  let a := liminf (fun n => 1 - dc (f n)) atTop
  obtain ⟨N, hlim, hN⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun n => 1 - dc (f n))
    (isCoboundedUnder_ge_of_eventually_le _ (hbounds.mono fun _ hn => hn.2))
    (isBoundedUnder_of_eventually_ge (hbounds.mono fun _ hn => hn.1))
  have hbest := best_along hf hb ha hN (a := a) hlim
  have hlower (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) : Psi b ≤ a + 10 * b * ε := by
    obtain ⟨s,k,B,q,C,hs,hk,hq,hq',hC,ht,hfit⟩ := hcompress D hD.1 N hN ε he he'
    exact (Psi_le_compression hb.le hk hq hq' hC ht).trans
      (lower_for_blocks hcross hrot hclt hf ha (N := N ∘ s) (hN.comp hs)
        he.le hq hC ht hfit (hbest.comp hs))
  by_contra! h
  change a < Psi b at h
  let e := (Psi b - a) / (20 * b)
  have hp : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have ht := hlower (min e (1/4)) (by positivity) (by exact (min_le_right _ _).trans_lt (by norm_num))
  have hu := mul_le_mul_of_nonneg_left (min_le_left e (1/4)) (by positivity : 0 ≤ 10 * b)
  have he : 10 * b * e = (Psi b - a) / 2 := by unfold e; field_simp; ring
  linarith

end Envelope
end Diagonal

