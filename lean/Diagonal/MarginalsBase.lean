-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OneDimPrekopa
public import Diagonal.Frames
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Marginals
open OneDim.Projection Real
variable {n : ℕ} {f : Density n}

/-! A law has a global exponential envelope. Only the multiplying constant
and decay rate depend on the law. This also applies to a normalized tilt. -/

theorem envelope (hf : IsLaw f) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ x, f x ≤ C * exp (-b * ‖x‖) := by
  obtain ⟨z,hz,hm⟩ := hf.asLogLaw.mode
  obtain ⟨R,hR⟩ := (LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass
    hf.upper hf.concave (show 0 < f z / exp 1 by positivity)).isBounded.exists_norm_le
  let D := max 1 (R + ‖z‖)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨exp (1 + log (f z)), D⁻¹, exp_pos _, inv_pos.mpr hD, fun x => ?_⟩
  rcases (hf.nonneg x).eq_or_lt with he | hx
  · rw [← he]; positivity
  let t := log (f z) - log (f x)
  have ht : 0 ≤ t := sub_nonneg.mpr (log_le_log hx (hm _))
  have hp : 0 < 1 + t := by positivity
  let r := (1 + t)⁻¹
  have hr : 0 ≤ r := (inv_pos.mpr hp).le
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrt : r * t ≤ 1 := by
    rw [show r = (1 + t)⁻¹ from rfl, ← div_eq_inv_mul, div_le_iff₀ hp]
    linarith
  let y := r • x + (1 - r) • z
  have hs : r + (1 - r) = 1 := by ring
  have hy : 0 < f y := hf.concave.1 hx hz hr (sub_nonneg.mpr hr') hs
  have hc := hf.concave.2 hx hz hr (sub_nonneg.mpr hr') hs
  change r * log (f x) + (1-r) * log (f z) ≤ log (f y) at hc
  have he : f z / exp 1 ≤ f y := by
    rw [← exp_log hz, ← exp_sub, ← exp_log hy, exp_le_exp]
    unfold t at hrt
    linarith only [hrt,hc]
  have hz' : ‖(1 - r) • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr')]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr)
  have hnorm := norm_sub_le y ((1 - r) • z)
  rw [show y - (1-r) • z = r • x from add_sub_cancel_right _ _,
    norm_smul, Real.norm_of_nonneg hr] at hnorm
  have h : r * ‖x‖ ≤ D := hnorm.trans ((add_le_add (hR y he) hz').trans (le_max_right _ _))
  have h' : D⁻¹ * ‖x‖ ≤ 1 + t := by
    rw [← div_eq_inv_mul, div_le_iff₀ hD, mul_comm]
    unfold r at h
    rwa [← div_eq_inv_mul, div_le_iff₀ hp] at h
  rw [← exp_add, ← Real.log_le_iff_le_exp hx, neg_mul]
  unfold t at h'
  linarith only [h']

theorem exp_int (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : V k => exp (-b * ‖z‖)) := by
  cases k with
  | zero =>
    rw [show (volume : Measure (V 0)) = Measure.dirac 0 from Measure.volume_pi_eq_dirac _]
    exact integrable_dirac (by simp)
  | succ k =>
    apply (integrable_fun_norm_addHaar (volume : Measure (V (k+1)))
      (f := fun r => exp (-b * r))).mpr
    simpa only [smul_eq_mul, Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ((Module.finrank ℝ (V (k+1)) - 1 : ℕ) : ℝ)) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0)
          (Nat.cast_nonneg _)) zero_lt_one hb

section
variable {k : ℕ} {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {T : X × V k → V n}

def profile (f : Density n) (T : X × V k → V n) (x : X) := ∫ z, f (T (x,z))

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem domination (hf : IsLaw f) (hd : ∀ x z, ‖z‖ ≤ ‖T (x,z)‖) :
    ∃ H : V k → ℝ, Integrable H ∧ ∀ x z, f (T (x,z)) ≤ H z := by
  obtain ⟨C,b,hC,hb,h⟩ := envelope hf
  refine ⟨_,(exp_int k hb).const_mul C,fun x z => (h _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hd x z) (neg_nonpos.mpr hb.le))) hC.le

omit [FirstCountableTopology X] in
theorem fiber_int (hf : IsLaw f) (ht : Continuous T) (hd : ∀ x z, ‖z‖ ≤ ‖T (x,z)‖)
    (x : X) : Integrable (fun z => f (T (x,z))) := by
  obtain ⟨H,hH,h⟩ := domination hf hd
  apply hH.mono' ((hf.upper.comp (ht.comp (continuous_const.prodMk continuous_id))).measurable
    |>.aestronglyMeasurable)
  exact .of_forall fun z => (Real.norm_of_nonneg (hf.nonneg _)).trans_le (h x z)

/-- Apply dominated convergence to the positive part of the increment. -/
theorem profile_upper (hf : IsLaw f) (ht : Continuous T) (hd : ∀ x z, ‖z‖ ≤ ‖T (x,z)‖) :
    UpperSemicontinuous (profile f T) := by
  intro x a ha
  change profile f T x < a at ha
  obtain ⟨H,hH,h⟩ := domination hf hd
  let d (u : X) (z : V k) := max (f (T (u,z)) - f (T (x,z))) 0
  have hm (u : X) : Measurable (fun z : V k => f (T (u,z))) :=
    (hf.upper.comp (ht.comp (continuous_const.prodMk continuous_id))).measurable
  have hd' (u : X) : Measurable (d u) := ((hm u).sub (hm x)).max measurable_const
  have hle (u : X) : ∀ᵐ z, ‖d u z‖ ≤ H z := by
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_max_right _ _ : 0 ≤ d u z)]
    exact max_le ((sub_le_self _ (hf.nonneg _)).trans (h u z)) ((hf.nonneg _).trans (h x z))
  have hlim (z : V k) : Tendsto (fun u => d u z) (𝓝 x) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b hb => .of_forall fun _ => hb.trans_le (le_max_right _ _),
      fun b hb => ?_⟩
    have hc : Continuous (fun u : X => T (u,z)) := ht.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(hf.upper.comp hc) x (b + f (T (x,z))) (lt_add_of_pos_left _ hb)] with u hu
    exact max_lt (sub_lt_iff_lt_add.mpr hu) hb
  have hconv : Tendsto (fun u => ∫ z, d u z) (𝓝 x) (𝓝 (∫ _z : V k, (0:ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence H
      (.of_forall fun u => (hd' u).aestronglyMeasurable) (.of_forall hle) hH (.of_forall hlim)
  rw [integral_zero] at hconv
  filter_upwards [hconv.eventually (gt_mem_nhds (sub_pos.mpr ha))] with u hu
  have hi := fiber_int hf ht hd
  have hdiff := integral_mono ((hi u).sub (hi x))
    (hH.mono' (hd' u).aestronglyMeasurable (hle u))
    (show (fun z => f (T (u,z))) - (fun z => f (T (x,z))) ≤ d u from fun z => le_max_left _ _)
  simp only [Pi.sub_apply] at hdiff
  rw [integral_sub (hi u) (hi x)] at hdiff
  exact (sub_lt_sub_iff_right (profile f T x)).mp (lt_of_le_of_lt hdiff hu)

end

end Diagonal.Marginals
