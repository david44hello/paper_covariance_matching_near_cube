-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceSmooth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs
open PriceSums
variable {n : ℕ} {f : Density n}

def first (f : Density n) (i j : Fin n) (a b t : ℝ) :=
  ∫ x, firstTerm (x i) (x j) a b t * retained f x

def secondTerm (u x : V n) (i j : Fin n) :=
  pairTerm (weight x) (slope u x) (curvature x) i j

def signAt (u : V n) (i : Fin n) : ℝ := if 0 ≤ u i then 1 else -1

theorem sign_abs (u : V n) (i) : |signAt u i| = 1 := by unfold signAt; split <;> norm_num

theorem retained_int (hf : IsLaw f) : Integrable (retained f) :=
  hf.integrable.inf (cube_isLaw _).integrable

theorem retained_off (hf : IsLaw f) : OnCube (retained f) := by
  intro x hx
  rw [retained,cube_off_Q _ hx,min_eq_right (hf.nonneg x)]

theorem test_int (hf : IsLaw f) {g : Density n} (hc : Continuous g) :
    Integrable (fun x => g x * retained f x) :=
  Linear.continuous_int hc (retained_int hf) (retained_off hf)

theorem first_cont (i j : Fin n) (a b t : ℝ) :
    Continuous (fun x : V n => firstTerm (x i) (x j) a b t) := by
  unfold firstTerm endpointSlope endpointWeight
  fun_prop

theorem second_cont (i j : Fin n) (u : V n) :
    Continuous (fun x : V n => secondTerm u x i j) := by
  unfold secondTerm pairTerm curvature weight slope endpointWeight endpointSlope
  fun_prop

theorem occupancy_deriv (hf : IsLaw f) (i j : Fin n) {a b : ℝ} (ha : |a| = 1)
    (hb : |b| = 1) (s : ℝ) :
    HasDerivAt (occupancy f i j a b) (first f i j a b s) s := by
  let F := fun t (x : V n) => integrand f i j a b (t,x)
  let D := fun t (x : V n) => firstTerm (x i) (x j) a b t * retained f x
  have hF (t : ℝ) : Integrable (F t) :=
    test_int hf (g := fun x => endpointWeight (x i + a*t) * endpointWeight (x j + b*t))
      (by unfold endpointWeight; fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun x => 2 * retained f x) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) (hF s)
    (test_int hf (first_cont i j a b s)).aestronglyMeasurable ?_ ((retained_int hf).const_mul _) ?_).2
  · filter_upwards with x
    intro t _
    unfold D
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (retained_nn hf x)]
    exact mul_le_mul_of_nonneg_right (first_bound _ _ ha hb t) (retained_nn hf x)
  filter_upwards with x
  intro t _
  exact (d_pair (x i) (x j) a b t).mul_const (retained f x)

theorem ae_no_endpoint (i : Fin n) : ∀ᵐ x : V n, |x i| ≠ 1 := by
  have hp : ∀ᵐ x : V n, x i ≠ 1 := Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 1
  have hm : ∀ᵐ x : V n, x i ≠ -1 := Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (-1)
  filter_upwards [hp,hm] with x hx hy
  rcases le_total 0 (x i) with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact fun he => hy (by linarith)

theorem occupancy_second (hf : IsLaw f) (i j : Fin n) (u : V n) :
    HasDerivAt (first f i j (signAt u i) (-signAt u j))
      (∫ x, secondTerm u x i j * retained f x) 0 := by
  let a := signAt u i
  let b := -signAt u j
  have ha : |a| = 1 := sign_abs _ _
  have hb : |b| = 1 := by unfold b; rw [abs_neg,sign_abs]
  let F := fun t (x : V n) => firstTerm (x i) (x j) a b t * retained f x
  let G := fun x => secondTerm u x i j * retained f x
  have hF (t : ℝ) : Integrable (F t) := test_int hf (first_cont i j a b t)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := G)
    (bound := fun x => 10 * retained f x) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) (hF 0)
    (test_int hf (second_cont i j u)).aestronglyMeasurable ?_ ((retained_int hf).const_mul _) ?_).2
  · filter_upwards with x
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s _ t _
    simp only [F,Real.dist_eq,← sub_mul,abs_mul,Real.coe_nnabs,abs_of_nonneg (retained_nn hf x)]
    have h := mul_le_mul_of_nonneg_right (first_lip (x i) (x j) ha hb s t) (retained_nn hf x)
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 10)]
    linarith only [h]
  filter_upwards [ae_no_endpoint i,ae_no_endpoint j] with x hi hj
  by_cases hx : x ∈ Q n
  · have h := (d_first (lt_of_le_of_ne (hx i) hi) (lt_of_le_of_ne (hx j) hj) ha hb).mul_const
      (retained f x)
    convert h using 1
    simp only [G,secondTerm,pairTerm,curvature,weight,slope,a,b,signAt]
    ring
  simp only [F,G,retained_off hf x hx,mul_zero]
  exact hasDerivAt_const _ _

/-- The second derivative of log F is nonpositive at 0.
Differentiability of the first derivative is needed only there. -/
theorem log_second {F G : ℝ → ℝ} {d : ℝ}
    (hl : ConcaveOn ℝ {t | 0 < F t} (fun t => Real.log (F t)))
    (hp : 0 < F 0) (hg : ∀ t, HasDerivAt F (G t) t) (hd : HasDerivAt G d 0) :
    d * F 0 ≤ G 0 ^ 2 := by
  have he (t : ℝ) (ht : 0 < F t) :
      HasDerivAt (fun t => Real.log (F t)) (G t / F t) t := (hg t).log ht.ne'
  have ha : AntitoneOn (fun t => G t / F t) {t | 0 < F t} := by
    intro x hx y hy h
    dsimp only
    rw [← (he x hx).deriv,← (he y hy).deriv]
    exact hl.antitoneOn_deriv (fun t ht => (he t ht).differentiableAt) hx hy h
  have hh := ha.derivWithin_nonpos (x := (0:ℝ))
  have hn : {t | 0 < F t} ∈ 𝓝 (0:ℝ) := (hg 0).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
  rw [derivWithin_of_mem_nhds hn] at hh
  have hder : HasDerivAt (fun t => G t / F t) ((d * F 0 - G 0 * G 0) / (F 0)^2) 0 :=
    hd.div (hg 0) hp.ne'
  rw [hder.deriv,div_le_iff₀ (by positivity),zero_mul,sub_nonpos,← sq] at hh
  exact hh

end Diagonal.Transition.Pairs
