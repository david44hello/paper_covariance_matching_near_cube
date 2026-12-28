-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearSelection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! The one-sided objective of §7. A quadratic finite-difference estimate
gives stationarity and the left-endpoint estimate without differentiating
under an integral sign. -/

def penalty (b p : ℝ) :=
  if p < b then b * (Real.log b - Real.log p) - b + p else 0

def loss (f : Density n) (t : ℝ) (v : V n) : Density n :=
  fun x => penalty (f x) (kernel t v x)
def objective (f : Density n) (t : ℝ) (v : V n) := mass (loss f t v)

lemma penalty_nn {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    0 ≤ b * (Real.log b - Real.log p) - b + p := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hb)) hb.le
  rw [Real.log_div hp.ne' hb.ne', mul_sub b (p/b), mul_div_cancel₀ _ hb.ne'] at h
  linarith

lemma penalty_nonneg (b : ℝ) {p : ℝ} (hp : 0 < p) : 0 ≤ penalty b p := by
  unfold penalty
  split
  · rename_i h
    exact penalty_nn (hp.trans h) hp
  · exact le_rfl

lemma penalty_step {b p z : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (hz : |z| ≤ 1) :
    penalty b (p * Real.exp z) ≤ penalty b p - z * max (b-p) 0 + z^2 * b := by
  have hq := mul_pos hp (Real.exp_pos z)
  have hlog : Real.log (p * Real.exp z) = Real.log p + z := by
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hz)
  rcases lt_or_ge p b with h|h
  · have hb' := hp.trans h
    have hq' : penalty b (p * Real.exp z) ≤
        b * (Real.log b - Real.log (p * Real.exp z)) - b + p * Real.exp z := by
      unfold penalty
      split
      · exact le_rfl
      · exact penalty_nn hb' hq
    rw [hlog] at hq'
    rw [show penalty b p = b * (Real.log b - Real.log p) - b + p by simp [penalty,h], max_eq_left (sub_nonneg.mpr h.le)]
    linarith [mul_le_mul_of_nonneg_right he hp.le,
      mul_le_mul_of_nonneg_left h.le (sq_nonneg z)]
  · rw [show penalty b p = 0 by simp [penalty, not_lt.mpr h], max_eq_right (sub_nonpos.mpr h),
      mul_zero, sub_zero, zero_add]
    unfold penalty
    split
    · rename_i h'
      have hb' := hq.trans h'
      have hh := mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (div_pos hb' hp)) hb'.le
      rw [Real.log_div hb'.ne' hp.ne'] at hh
      have h₁ : (p-b)*Real.exp z ≤ b*(1-b/p) := by
        have h₂ : Real.exp z ≤ b/p := (le_div_iff₀' hp).mpr h'.le
        apply (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h)).trans
        rw [sub_mul, mul_div_cancel₀ _ hp.ne']
        linarith
      rw [hlog]
      linarith [mul_le_mul_of_nonneg_right he hb]
    · exact mul_nonneg (sq_nonneg _) hb

variable {f : Density n} {t : ℝ} {v : V n}

lemma integrate_step (hf : IsLaw f) (hc : OnCube f)
    (hi : Integrable (loss f t v))
    {z : Density n} {a : ℝ} (hz : ∀ x ∈ Q n, |z x| ≤ a) (ha : a ≤ 1)
    (hz' : Integrable (fun x => z x * excess f (tilt t v) x)) :
    Integrable (fun x => penalty (f x) (kernel t v x * Real.exp (z x))) →
    (∫ x, penalty (f x) (kernel t v x * Real.exp (z x))) ≤
      objective f t v - (∫ x, z x * excess f (tilt t v) x) + a^2 := by
  intro hj
  have h1 : Integrable (fun x => loss f t v x - z x * excess f (tilt t v) x + a^2 * f x) :=
    (hi.sub' hz').add (hf.integrable.const_mul _)
  apply (integral_mono hj h1 ?_).trans
  · rw [integral_add (hi.sub' hz') (hf.integrable.const_mul _),
      integral_sub hi hz', integral_const_mul, hf.mass, mul_one]
    exact le_rfl
  intro x
  dsimp only
  rw [excess_kernel hc]
  by_cases hx : x ∈ Q n
  · apply (penalty_step (hf.nonneg x) (kernel_pos _ _ _) ((hz x hx).trans ha)).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((hz x hx).trans (le_abs_self _))) (hf.nonneg x)) _
  · have h := kernel_pos t v x
    have h' := mul_pos h (Real.exp_pos (z x))
    simp [loss, penalty, hc x hx, h.le, h'.le, not_lt.mpr]


lemma excess_range (hf : IsLaw f) (t : ℝ) (v : V n) (x : V n) :
    0 ≤ excess f (tilt t v) x ∧ excess f (tilt t v) x ≤ f x :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (tilt_nonneg t v x)) (hf.nonneg x)⟩

lemma objective_center (hf : IsLaw f) (hc : OnCube f)
    (hi : ∀ u : V n, Integrable (loss f t u))
    (hmin : ∀ u : V n, objective f t v ≤ objective f t u) :
    Centered (excess f (tilt t v)) := by
  let w := excess f (tilt t v)
  have hw : Integrable w := excess_int hf.integrable (rel_int (factor_cont t v))
  have ho : OnCube w := excess_off hc (rel_off _)
  ext i
  let b := mean w i / 2
  have hm : |mean w i| ≤ 1 := by
    unfold mean
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono (coord_int hw ho i).abs hf.integrable ?_).trans hf.mass.le
    intro x
    by_cases hx : x ∈ Q n
    · change |x i * w x| ≤ f x
      rw [abs_mul, abs_of_nonneg (show 0 ≤ w x from (excess_range hf t v x).1)]
      exact (mul_le_of_le_one_left (excess_range hf t v x).1 (hx i)).trans
        (excess_range hf t v x).2
    · simp [ho x hx, hf.nonneg]
  have hb : |b| ≤ 1 := by unfold b; rw [abs_div]; norm_num; linarith
  let u : V n := fun j => v j + if j = i then b else 0
  have he (x : V n) : kernel t v x * Real.exp (b * x i) = kernel t u x := by
    have hh : dot u x = dot v x + b * x i := by
      simp [u, dot, add_mul, Finset.sum_add_distrib, ite_mul]
    unfold kernel factor
    rw [hh, ← add_assoc, Real.exp_add (-t + dot v x)]
    ring
  have hz : Integrable (fun x => b * x i * w x) := by
    simp_rw [mul_assoc]
    exact (coord_int hw ho i).const_mul b
  have h := integrate_step hf hc (hi v) (z := fun x => b * x i)
    (a := |b|) (by
      intro x hx
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hx i)) hb hz
  simp_rw [he] at h
  have hh := (hmin u).trans (h (hi u))
  simp_rw [mul_assoc b, integral_const_mul, sq_abs] at hh
  change objective f t v ≤ objective f t v - b * mean w i + b^2 at hh
  change mean w i = 0
  unfold b at hh
  nlinarith

lemma mass_small (hf : IsLaw f) (hc : OnCube f)
    (hi : ∀ s : ℝ, Integrable (loss f s v)) :
    mass (excess f (tilt t v)) ^ 2 ≤ 4 * objective f t v := by
  let w := excess f (tilt t v)
  let a := mass w / 2
  have hw : Integrable w := excess_int hf.integrable (rel_int (factor_cont t v))
  have ha : 0 ≤ a := div_nonneg (integral_nonneg (fun x => (excess_range hf t v x).1))
    (by norm_num)
  have ha' : a ≤ 1 := by
    have h : mass w ≤ 1 := (integral_mono hw hf.integrable (fun x =>
      (excess_range hf t v x).2)).trans hf.mass.le
    unfold a
    linarith
  have he (x : V n) : kernel t v x * Real.exp a = kernel (t-a) v x := by
    unfold kernel factor
    rw [show -(t-a) + dot v x = -t + dot v x + a by ring, Real.exp_add (-t + dot v x)]
    ring
  have hh := integrate_step hf hc (hi t) (z := fun _ => a)
    (fun _ _ => (abs_of_nonneg ha).le) ha' (hw.const_mul a)
  simp_rw [he] at hh
  have h := hh (hi (t-a))
  rw [integral_const_mul] at h
  have h0 : 0 ≤ objective f (t-a) v :=
    integral_nonneg fun x => penalty_nonneg (f x) (kernel_pos _ _ _)
  change objective f (t-a) v ≤ objective f t v - a * mass w + a^2 at h
  change mass w ^ 2 ≤ _
  unfold a at h
  linarith



lemma supporting_upper (hf : IsLaw f) (hi : Integrable (loss f t v))
    (ht : start f < t) (h : ∀ x, f x ≤ kernel (start f) v x) :
    objective f t v ≤ t - start f := by
  apply (integral_mono hi (hf.integrable.const_mul (t - start f)) ?_).trans
  · rw [integral_const_mul, hf.mass, mul_one]
  intro x
  unfold loss penalty
  split
  · rename_i hh
    have h0 := (kernel_pos t v x).trans hh
    have hx := Real.log_le_log h0 (h x)
    have he (s : ℝ) : Real.log (kernel s v x) =
        -s + dot v x + Real.log (((2:ℝ)^n)⁻¹) := by
      rw [kernel, factor, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    rw [he] at hx
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hx h0.le]
  · exact mul_nonneg (sub_nonneg.mpr ht.le) (hf.nonneg x)

structure Minimizers (f : Density n) (Vt : ℝ → V n) : Prop where
  integrable : ∀ t v, Integrable (loss f t v)
  supporting : ∃ v, ∀ x, f x ≤ kernel (start f) v x
  minimum : ∀ t, start f < t → ∀ v, objective f t (Vt t) ≤ objective f t v
  contMass : ContinuousOn (fun t => mass (excess f (tilt t (Vt t)))) (Ioi (start f))
  contSet : ContinuousOn (fun t => inactive f (tilt t (Vt t))) (Ioi (start f))

def Minimization : Prop := ∀ {n : ℕ} [NeZero n] {f : Density n}, IsLaw f → OnCube f →
  0 < f 0 → L1 (fun x => f x - cube n x) ≤ 1/4 → ∃ Vt, Minimizers f Vt

theorem variational_of_min (hm : Minimization) : Variational := by
  intro n hn f hf hc h0 hl
  obtain ⟨Vt, h⟩ := hm hf hc h0 hl
  refine ⟨Vt, fun t ht => objective_center hf hc (h.integrable t) (h.minimum t ht),
    ?_, h.contMass, h.contSet⟩
  obtain ⟨v,hv⟩ := h.supporting
  have hupper : Tendsto (fun t => Real.sqrt (4 * (t - start f))) (𝓝[>] (start f)) (𝓝 0) := by
    have hh : Continuous (fun t => Real.sqrt (4 * (t - start f))) := by fun_prop
    simpa using (hh.continuousWithinAt (x := start f) (s := Ioi (start f))).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun t => integral_nonneg fun x => (excess_range hf t (Vt t) x).1
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    apply Real.le_sqrt_of_sq_le
    apply (mass_small hf hc (fun s => h.integrable s (Vt t))).trans
    exact mul_le_mul_of_nonneg_left ((h.minimum t ht v).trans
      (supporting_upper hf (h.integrable t v) ht hv)) (by norm_num)


end Linear
end Diagonal
