-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapCutsThin

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Envelope.Cuts
open Matrix
open Diagonal.Transition.CapOrder (LocalRows row_dot)
open LogConcaveEntropy278.Affine (mat mat_apply)

variable {n : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

open Diagonal.Transition.CapOrder (lap lap_bounds w k ell w_eq w_zero ell_top k_top
  Rate tilt scaled tilt_exp)
variable {a : ℕ → ℝ} {u v : ∀ n, V n} {c r : ℝ}

/-- Once the log probability is bounded away from the rate exponent, even
a fixed multiple is negligible compared with the cut mass. -/
theorem rare {p : ℕ → ℝ} (ha : Transition.small a) (hp : Rate a p c) (hc : c < -1) :
    Tendsto (fun n => p n / a n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ha.1,hp.pos,Rate.lt ha hp (Rate.shift ha (own_rate ha) hε) hc] with n h1 h2 h3
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos h2 h1.1),div_lt_iff₀ h1.1]
  exact h3

def boundMG (v : V n) (z s : ℝ) := gen v z * Real.exp (-(z*s))

theorem bound_small (ha : Transition.small a) (hm : Transition.moderate a) (hu : Flat u)
    (hnorm : ∀ᶠ n in atTop, u n ⬝ᵥ u n = r) (hc : 0 < c) {d : ℝ}
    (hd : c^2*r-2*c*d < -1) :
    Tendsto (fun n => boundMG (u n) (tilt a c n) (d*k a n) / a n) atTop (𝓝 0) := by
  have h := (gen_rate ha hm hu hnorm hc).mul
    (tilt_exp (-c) (x:=fun n => d*k a n) (scaled ha d) ha)
  have ht := rare ha h (by linarith)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [boundMG,tilt,mul_neg,neg_mul]

theorem chernoff_small (ha : Transition.small a) (hm : Transition.moderate a) (hu : Flat u)
    (hnorm : ∀ᶠ n in atTop, u n ⬝ᵥ u n = 2) :
    Tendsto (fun n => prob (u n) (3/2*k a n) / a n) atTop (𝓝 0) := by
  have hh := bound_small ha hm hu hnorm (by norm_num : (0:ℝ)<3/4)
    (d:=3/2) (by norm_num)
  apply squeeze_zero' _ _ hh
  · filter_upwards [ha.1] with n hn
    exact div_nonneg (integral_nonneg (cube_isLaw n).nonneg) hn.1.le
  filter_upwards [ha.1,(ell_top ha).eventually (eventually_gt_atTop 0),
    (k_top ha).eventually (eventually_gt_atTop 0)] with n hn he hk
  apply div_le_div_of_nonneg_right _ hn.1.le
  rw [boundMG,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact chernoff _ _ (by unfold tilt w; positivity)

theorem Flat.add (hu : Flat u) (hv : Flat v) : Flat (fun n => u n+v n) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with n h1 h2 i
  simp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.sqrt_nonneg _)).trans
    (by rw [add_mul]; exact add_le_add (h1 i) (h2 i))

theorem Flat.neg (hu : Flat u) : Flat (fun n => -u n) := by
  obtain ⟨C,hC,he⟩ := hu
  exact ⟨C,hC,by simpa only [Pi.neg_apply,abs_neg] using he⟩

theorem abs_form (hn : 0 < n) (u : V n) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in {y | x < |form u y|}, cube n y) = 2*prob u x := by
  have h : 0 < Real.sqrt n := by positivity
  have he : {y | x < |form u y|} = {y | x/Real.sqrt n < |u ⬝ᵥ y|} := by
    ext y
    simp only [form,mem_ofPred,abs_mul,abs_of_pos h,div_lt_iff₀ h,mul_comm]
  rw [he]
  simpa only [mul_div_cancel₀ _ h.ne',tail] using tail_prob hn u (div_nonneg hx h.le)

theorem cover_two {D E F : Set (V n)} (hd : MeasurableSet D) (he : MeasurableSet E)
    (hf : MeasurableSet F) (h : D ⊆ E ∪ F) :
    (∫ x in D, cube n x) ≤ (∫ x in E, cube n x) + ∫ x in F, cube n x := by
  have hi := (cube_isLaw n).integrable
  rw [← integral_indicator hd, ← integral_indicator he, ← integral_indicator hf,
    ← integral_add (hi.indicator he) (hi.indicator hf)]
  apply integral_mono (hi.indicator hd) ((hi.indicator he).add (hi.indicator hf))
  intro x
  have hx := (cube_isLaw n).nonneg x
  have h' : x ∈ D → x ∈ E ∨ x ∈ F := fun hx => h hx
  have hz (S : Set (V n)) : 0 ≤ S.indicator (cube n) x :=
    indicator_nonneg (fun _ _ => (cube_isLaw n).nonneg _) _
  change D.indicator (cube n) x ≤ E.indicator (cube n) x + F.indicator (cube n) x
  by_cases hy : x ∈ D
  · rw [indicator_of_mem hy]
    rcases h' hy with h1|h2
    · rw [indicator_of_mem h1]
      exact le_add_of_nonneg_right (hz _)
    rw [indicator_of_mem h2]
    exact le_add_of_nonneg_left (hz _)
  rw [indicator_of_notMem hy]
  exact add_nonneg (hz _) (hz _)

variable (X : Cuts b M B)

theorem pair_bound (j l : Fin M.k) {v : ℝ} (hn : 0 < n) (hv : 0 ≤ v)
    (hj : 3/4*v < X.loc n j) (hl : 3/4*v < X.loc n l) :
    (∫ x in X.cap n j ∩ X.cap n l, cube n x) ≤
      2*prob (X.u n j + X.u n l) (3/2*v) + 2*prob (X.u n j + -X.u n l) (3/2*v) := by
  rw [← abs_form hn _ (by positivity : 0 ≤ 3/2*v),← abs_form hn _ (by positivity : 0 ≤ 3/2*v)]
  apply cover_two ((X.cap_meas n j).inter (X.cap_meas n l))
    (measurableSet_lt measurable_const (form_cont _).abs.measurable)
    (measurableSet_lt measurable_const (form_cont _).abs.measurable)
  intro x hx
  have hpos : 0 < Real.sqrt n := by positivity
  have h1 : 3/4*v < |form (X.u n j) x| := by
    rw [form,abs_mul,abs_of_pos hpos]
    exact hj.trans (mul_lt_mul_of_pos_left hx.1 hpos)
  have h2 : 3/4*v < |form (X.u n l) x| := by
    rw [form,abs_mul,abs_of_pos hpos]
    exact hl.trans (mul_lt_mul_of_pos_left hx.2 hpos)
  have hplus (a b : V n) : form (a+b) x = form a x+form b x := by rw [form,add_dotProduct,mul_add];rfl
  have hminus (a : V n) : form (-a) x = -form a x := by rw [form,neg_dotProduct,mul_neg];rfl
  simp only [mem_union,mem_ofPred,hplus,hminus]
  by_contra! hh
  rcases lt_abs.mp h1 with h1|h1 <;> rcases lt_abs.mp h2 with h2|h2 <;>
    linarith [(abs_le.mp hh.1).1,(abs_le.mp hh.1).2,(abs_le.mp hh.2).1,(abs_le.mp hh.2).2]

theorem pair_overlap (hb : 0 < b) : X.PairOverlap := by
  intro j l hjl
  have ha := (nominal hb).1
  have hm := (nominal hb).2.1
  have hp : ∀ᶠ n in atTop, (X.u n j+X.u n l) ⬝ᵥ (X.u n j+X.u n l) = 2 ∧
      (X.u n j + -X.u n l) ⬝ᵥ (X.u n j + -X.u n l) = 2 := by
    filter_upwards [X.ortho] with n hn
    simp only [add_dotProduct,dotProduct_add,neg_dotProduct,dotProduct_neg,hn,
      Matrix.one_apply_eq, Matrix.one_apply_ne hjl,Matrix.one_apply_ne hjl.symm]
    norm_num
  have hp1 := chernoff_small ha hm ((X.flat j).add (X.flat l)) (hp.mono fun _ h => h.1)
  have hp2 := chernoff_small ha hm ((X.flat j).add (X.flat l).neg) (hp.mono fun _ h => h.2)
  have hh := (hp1.const_mul 2).add (hp2.const_mul 2)
  rw [mul_zero,add_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · exact (rate_pos hb).mono fun n hn => div_nonneg (integral_nonneg (cube_isLaw _).nonneg) hn.le
  filter_upwards [X.loc_lower hb j (by norm_num : (0:ℝ)<3/4) (by norm_num),
    X.loc_lower hb l (by norm_num : (0:ℝ)<3/4) (by norm_num),
    rate_pos hb,eventually_gt_atTop 0] with n hj hl hr hn
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (X.pair_bound j l hn (Real.sqrt_nonneg _) hj hl) hr.le

theorem tail_estimate (hb : 0 < b) : X.TailEstimate :=
  tails_of_pairs hb (X.thin hb) (X.pair_overlap hb)

theorem cut_regime (hb : 0 < b) {C : ℝ} (hC : 0 < C) (hr : LocalRows C) :
    Regime X.laws b := regime hb (X.tail_estimate hb) (X.displacement hC hr)

end Diagonal.Envelope.Cuts
