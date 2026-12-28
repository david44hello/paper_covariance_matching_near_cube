-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingNormal
public import Diagonal.EnvelopeShift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open ProbabilityTheory

def lap (x : ℝ) := Real.exp (-|x|/2)
def response (v : V n) (s : ℝ) := avg fun x => lap (v ⬝ᵥ x + s)
def limitResponse (c s : ℝ) := ∫ x : ℝ, lap (c / Real.sqrt 3 * x + s) ∂gaussianReal 0 1

@[fun_prop] theorem lap_cont : Continuous lap := by unfold lap; fun_prop
theorem lap_nn (x : ℝ) : 0 ≤ lap x := (Real.exp_pos _).le
theorem lap_le (x : ℝ) : lap x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])

theorem lap_lip (x y : ℝ) : |lap x - lap y| ≤ |x-y| := by
  have h := abs_abs_sub_abs_le x y
  have h₁ := shift_loss (abs_nonneg x) (y := |y|)
  have h₂ := shift_loss (abs_nonneg y) (y := |x|)
  rw [abs_sub_comm] at h₁
  rw [abs_le]
  unfold lap
  constructor <;> linarith

theorem response_lip (v : V n) (s t : ℝ) : |response v s - response v t| ≤ |s-t| := by
  rw [← avg_const n |s-t|]
  refine avg_err (good_cont (by unfold dotProduct; fun_prop))
    (good_cont (by unfold dotProduct; fun_prop)) (good_cont continuous_const) fun x _ => ?_
  simpa using lap_lip (v ⬝ᵥ x + s) (v ⬝ᵥ x + t)

theorem energy_len (v : V n) : Real.sqrt (energy v) = Linear.len v := by
  simp [Linear.len,Linear.dot,energy,sq]

theorem response_bdd (v : V n) (s : ℝ) :
    |s| * response v s ≤ 2 + Real.sqrt (energy v) := by
  have hi : Continuous (fun x => |v ⬝ᵥ x|) := by unfold dotProduct; fun_prop
  rw [response,← avg_mul]
  refine (avg_mono (good_cont (by unfold dotProduct; fun_prop))
    (good_cont (show Continuous (fun x => 2 + |v ⬝ᵥ x|) by fun_prop)) ?_).trans ?_
  · intro x _
    let t := v ⬝ᵥ x + s
    have he : |t| * lap t ≤ 2 := by
      rw [lap,neg_div,Real.exp_neg,← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (|t|/2)]
    have h : |s| ≤ |t| + |v ⬝ᵥ x| := by simpa [t] using abs_sub (v ⬝ᵥ x + s) (v ⬝ᵥ x)
    refine (mul_le_mul_of_nonneg_right h (lap_nn t)).trans ?_
    rw [add_mul]
    exact add_le_add he (mul_le_of_le_one_right (abs_nonneg _) (lap_le _))
  rw [avg_add (good_cont continuous_const) (good_cont hi),avg_const,energy_len]
  have h := Linear.cube_abs (cube_isLaw n) v
  simp only [abs_mul,abs_of_nonneg ((cube_isLaw n).nonneg _)] at h
  exact add_le_add le_rfl h

theorem response_limit {N : Dims} (v : ∀ i, V (N i)) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hv : ∀ᶠ i in atTop, ∀ j, |v i j| ≤ d i)
    {c : ℝ} (hc : Tendsto (fun i => energy (v i)) atTop (𝓝 (c^2)))
    {s : ℕ → ℝ} {y : ℝ} (hs : Tendsto s atTop (𝓝 y)) :
    Tendsto (fun i => response (v i) (s i)) atTop (𝓝 (limitResponse c y)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => lap (x+y))
    (by fun_prop) 1 (by intro x; rw [Real.norm_eq_abs,abs_of_nonneg (lap_nn _)]; exact lap_le _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (central_limit v hd hv hc) f
  have he (i) : (∫ x, f x ∂(proj (v i) : Measure ℝ)) = response (v i) y := by
    rw [proj,ProbabilityMeasure.toMeasure_map,integral_map
      (by apply Measurable.aemeasurable; unfold dotProduct; fun_prop)
      f.continuous.aestronglyMeasurable,int_μ]
    simp only [smul_eq_mul,mul_comm (cube _ _)]
    rfl
  have hy : (∫ x, f x ∂(gauss c : Measure ℝ)) = limitResponse c y := by
    rw [gauss,ProbabilityMeasure.toMeasure_map,integral_map
      (by apply Measurable.aemeasurable; fun_prop) f.continuous.aestronglyMeasurable]
    rfl
  simp_rw [he,hy] at h
  apply h.congr_dist
  have hh := (hs.const_sub y).abs
  rw [sub_self,abs_zero] at hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [Real.dist_eq]; exact response_lip _ _ _) hh

theorem limit_zero {c : ℝ} (hc : 0 ≤ c) : limitResponse c 0 = Phi c := by
  unfold limitResponse Phi lap
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [add_zero,abs_mul,abs_of_nonneg (show 0 ≤ c / Real.sqrt 3 by positivity)]
  congr 1
  ring

theorem shift_max {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : limitResponse c y ≤ Phi c := by
  let A : Sq 1 := (c / Real.sqrt 3) • (1 : Sq 1)
  let p : V 1 := fun _ => 1
  have he (s : ℝ) :
      (∫ g, kernel16 (Real.sqrt 3) p (A *ᵥ g + fun _ => s) ∂normalVec 1) =
        limitResponse c s := by
    let f := fun x => lap (c / Real.sqrt 3 * x + s)
    have hh (g : V 1) : kernel16 (Real.sqrt 3) p (A *ᵥ g + fun _ => s) = ∏ i, f (g i) := by
      simp [A,p,smul_mulVec,kernel16,f,lap]
      field_simp
    simp_rw [hh]
    rw [integral_fintype_prod_eq_pow f,Fintype.card_fin,pow_one]
    rfl
  have h := gaussian_shift (Real.sqrt_nonneg 3) p A (fun _ => y)
  rw [he,payoff] at h
  rw [← limit_zero hc,← he 0]
  simpa only [show (fun _ : Fin 1 => (0:ℝ)) = (0:V 1) by rfl, add_zero] using h

theorem phi_anti {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ c) : Phi c ≤ Phi b := by
  have hi (a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun x : ℝ => lap (a / Real.sqrt 3 * x + 0)) (gaussianReal 0 1) :=
    bounded_integrable (by fun_prop) (fun _ => lap_nn _) (fun _ => lap_le _)
  have hc := hb.trans h
  rw [← limit_zero hb,← limit_zero hc]
  refine integral_mono (hi c hc) (hi b hb) fun x => ?_
  simp only [lap,add_zero,abs_mul,abs_of_nonneg (show 0 ≤ c / Real.sqrt 3 by positivity),
    abs_of_nonneg (show 0 ≤ b / Real.sqrt 3 by positivity)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity))
      (abs_nonneg _))) (by norm_num))

theorem phi_nn (b : ℝ) : 0 ≤ Phi b := integral_nonneg fun _ => (Real.exp_pos _).le

/-- Uniform in translations, so the complementary coordinates can be averaged
without a joint weak-convergence theorem. -/
theorem uniform_shift {b : ℝ} (hb : 0 < b) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (v : V n) (s : ℝ), (∀ i, |v i| ≤ δ) →
      Real.sqrt (energy v) ≤ K → b ≤ Real.sqrt (energy v) + δ →
      response v s ≤ Phi b + ε := by
  by_contra! h
  let d := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N v s hv hK hl hbad using fun i => h (d i) (by unfold d; positivity)
  let R := (2+K)/ε
  have hs (i) : s i ∈ Icc (-R) R := by
    apply abs_le.mp
    rw [show R = (2+K)/ε from rfl,le_div_iff₀ hε]
    have he : ε ≤ response (v i) (s i) :=
      (le_add_of_nonneg_left (phi_nn b)).trans (hbad i).le
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
      ((response_bdd _ _).trans (add_le_add le_rfl (hK i)))
  have hr (i) : Real.sqrt (energy (v i)) ∈ Icc (0:ℝ) K :=
    ⟨Real.sqrt_nonneg _, hK i⟩
  obtain ⟨c,hc,u,hu,htu⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨y,_,w,hw,htw⟩ := isCompact_Icc.tendsto_subseq (fun i => hs (u i))
  let z := u ∘ w
  have hz : Tendsto z atTop atTop := (hu.comp hw).tendsto_atTop
  have hnorm : Tendsto (fun i => Real.sqrt (energy (v (z i)))) atTop (𝓝 c) :=
    htu.comp hw.tendsto_atTop
  have henergy : Tendsto (fun i => energy (v (z i))) atTop (𝓝 (c^2)) := by
    refine (hnorm.pow 2).congr' (Eventually.of_forall fun i => ?_)
    exact Real.sq_sqrt (by unfold energy; positivity)
  have hcb : b ≤ c := by
    have h' := ge_of_tendsto (hnorm.add (hd.comp hz)) (Eventually.of_forall fun i => hl (z i))
    simpa using h'
  have hlim := response_limit (N := N ∘ z) (fun i => v (z i)) (hd.comp hz)
    (Eventually.of_forall fun i => hv (z i)) henergy (s := s ∘ z) htw
  have h' : Phi b + ε ≤ limitResponse c y := ge_of_tendsto hlim
    (Eventually.of_forall fun i => (hbad (z i)).le)
  exact (lt_add_of_pos_right _ hε).not_ge
    (h'.trans ((shift_max hc.1 y).trans (phi_anti hb.le hcb)))

end Diagonal.Transition.Crossing
