-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearWeighted
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Uniform second moments from log-concavity of halfspace probabilities.
On successive dyadic scales the mass drops by at least 50, while the
squared threshold grows by at most 9. The induction terminates because
the cube is compact. -/

def half (u : V n) (s : ℝ) := {x | s < dot u x}
def survival (f : Density n) (u : V n) (s : ℝ) := mass ((half u s).indicator f)
def tailMoment (f : Density n) (u : V n) (s : ℝ) :=
  ∫ x, dot u x ^ 2 * (half u s).indicator f x

/-- The Prékopa midpoint inequality for parallel halfspaces. -/
def HalfspaceMidpoint : Prop :=
  ∀ {n : ℕ} {f : Density n}, IsLaw f → OnCube f → ∀ (u : V n) (a b : ℝ),
    survival f u a * survival f u b ≤ survival f u ((a+b)/2)^2

variable {f : Density n} {u : V n} {s : ℝ}

lemma half_mt (u : V n) (s : ℝ) : MeasurableSet (half u s) :=
  measurableSet_lt measurable_const (dot_cont u).measurable

lemma half_int (hf : IsLaw f) (u : V n) (s : ℝ) :
    Integrable ((half u s).indicator f) := hf.integrable.indicator (half_mt _ _)

lemma tail_int (hf : IsLaw f) (hc : OnCube f) (u : V n) (s : ℝ) :
    Integrable (fun x => dot u x ^ 2 * (half u s).indicator f x) :=
  continuous_int (g := fun x => dot u x ^ 2) ((dot_cont u).pow 2) (half_int hf u s)
    (by intro x hx; simp [indicator, hc x hx])

lemma half_nn (hf : IsLaw f) (u : V n) (s : ℝ) : 0 ≤ survival f u s :=
  integral_nonneg (indicator_nonneg (fun x _ => hf.nonneg x))

lemma small_outside (hf : IsLaw f) (hu : dot u u = 1) (hj : J f ≤ 1/1000)
    {A : Set (V n)} (hm : MeasurableSet A) (ha : ∀ x ∈ A, 20 ≤ |dot u x|) :
    mass (A.indicator f) ≤ 1/100 := by
  have hi : Integrable (fun x => dot u x ^ 2 * cube n x) :=
    continuous_int (g := fun x => dot u x ^ 2) ((dot_cont u).pow 2)
      (cube_isLaw n).integrable (cube_off n)
  have hh : Integrable (fun x => 2 * (Real.sqrt (f x) - Real.sqrt (cube n x))^2 +
      (1/200) * (dot u x ^ 2 * cube n x)) :=
    ((J_int hf).const_mul _).add (hi.const_mul _)
  have h := integral_mono (hf.integrable.indicator hm) hh (by
    intro x
    change A.indicator f x ≤ 2 * (Real.sqrt (f x) - Real.sqrt (cube n x))^2 +
      (1/200) * (dot u x ^ 2 * cube n x)
    have hc := (cube_isLaw n).nonneg x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hv : 400 ≤ dot u x ^ 2 := by nlinarith [ha x hx, sq_abs (dot u x)]
      nlinarith [sq_nonneg (Real.sqrt (f x) - 2 * Real.sqrt (cube n x)),
        Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt hc, mul_le_mul_of_nonneg_right hv hc]
    · rw [indicator_of_notMem hx]
      positivity)
  rw [integral_add ((J_int hf).const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have hu' := square_dot hu
  unfold square moment at hu'
  unfold mass
  unfold J at hj
  linarith

lemma survival_small (hf : IsLaw f) (hu : dot u u = 1) (hj : J f ≤ 1/1000)
    (hs : 20 ≤ s) : survival f u s ≤ 1/100 :=
  small_outside hf hu hj (half_mt _ _) fun _ hx =>
    (hs.trans (le_of_lt hx)).trans (le_abs_self _)

lemma survival_large (hf : IsLaw f) (hu : dot u u = 1) (hj : J f ≤ 1/1000) :
    1/2 ≤ survival f u (-20) := by
  have hA := half_mt u (-20)
  have h := small_outside hf hu hj hA.compl (by
    intro x hx
    change ¬ -20 < dot u x at hx
    linarith [neg_le_abs (dot u x)])
  have he : survival f u (-20) + mass ((half u (-20))ᶜ.indicator f) = 1 := by
    unfold survival mass
    rw [← integral_add (half_int hf u (-20)) (hf.integrable.indicator hA.compl)]
    convert hf.mass using 2
    ext x
    by_cases hx : x ∈ half u (-20) <;> simp [hx]
  linarith


lemma tail_decay (hmid : HalfspaceMidpoint) (hf : IsLaw f) (hc : OnCube f)
    (hu : dot u u = 1) (hj : J f ≤ 1/1000) (hs : 20 ≤ s) :
    survival f u (2*s+20) ≤ survival f u s / 50 := by
  have h := hmid hf hc u (-20) (2*s+20)
  rw [show (-20 + (2*s+20))/2 = s by ring] at h
  linarith [mul_le_mul_of_nonneg_right (survival_large hf hu hj) (half_nn hf u (2*s+20)),
    mul_le_mul_of_nonneg_right (survival_small hf hu hj hs) (half_nn hf u s)]

lemma tail_step (hf : IsLaw f) (hc : OnCube f) (u : V n)
    {s b : ℝ} (hs : 20 ≤ s) :
    tailMoment f u s ≤ b^2 * survival f u s + tailMoment f u b := by
  have hh : Integrable (fun x => b^2 * (half u s).indicator f x +
      dot u x ^ 2 * (half u b).indicator f x) :=
    ((half_int hf u s).const_mul _).add (tail_int hf hc u b)
  apply (integral_mono (tail_int hf hc u s) hh ?_).trans
  · rw [integral_add ((half_int hf u s).const_mul _) (tail_int hf hc u b), integral_const_mul]
    exact le_rfl
  intro x
  have h0 := hf.nonneg x
  simp only [half, indicator, mem_ofPred_eq]
  by_cases hb : b < dot u x
  · simp only [hb, ↓reduceIte]
    by_cases h : s < dot u x <;> simp only [h, ↓reduceIte] <;>
      nlinarith [mul_nonneg (sq_nonneg b) h0, mul_nonneg (sq_nonneg (dot u x)) h0]
  · simp only [hb, ↓reduceIte, mul_zero, add_zero]
    by_cases hx : s < dot u x
    · simp only [hx, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (by nlinarith : dot u x ^ 2 ≤ b^2) h0
    · simp [hx]

lemma tail_moment_bound (hmid : HalfspaceMidpoint) (hf : IsLaw f) (hc : OnCube f)
    (hu : dot u u = 1) (hj : J f ≤ 1/1000) (hs : 20 ≤ s) :
    tailMoment f u s ≤ 16 * s^2 * survival f u s := by
  obtain ⟨C,hC⟩ := (Q_body n).1.exists_bound_of_continuousOn (dot_cont u).continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt C
  suffices ∀ k : ℕ, ∀ a : ℝ, 20 ≤ a → C ≤ a + k →
      tailMoment f u a ≤ 16 * a^2 * survival f u a from
    this m s hs (by linarith)
  intro k
  induction k with
  | zero =>
    intro a _ ha
    have hh : (half u a).indicator f = 0 := by
      ext x
      by_cases hx : x ∈ Q n
      · have hh' := hC x hx
        rw [Real.norm_eq_abs] at hh'
        have hm' : x ∉ half u a := by
          change ¬ a < dot u x
          push Not
          simp only [Nat.cast_zero] at ha
          linarith [le_abs_self (dot u x)]
        simp [hm']
      · simp [indicator, hc x hx]
    simp [tailMoment, survival, mass, hh]
  | succ k ih =>
    intro a ha hb
    rw [Nat.cast_succ] at hb
    have hI := ih (2*a+20) (by linarith) (by linarith)
    have hsq : (2*a+20)^2 ≤ 9*a^2 := by nlinarith
    have hn := half_nn hf u a
    have hd := tail_decay hmid hf hc hu hj ha
    have h1 := mul_le_mul_of_nonneg_right hsq hn
    have h2 := mul_le_mul hsq hd (half_nn hf _ _) (by positivity)
    apply (tail_step hf hc u (b := 2*a+20) ha).trans
    linarith [mul_nonneg (sq_nonneg a) hn]



theorem projection_bound (hmid : HalfspaceMidpoint) : ProjectionBound 600 (1/1000) := by
  intro n f hf hc hj u hu
  let v := (-1:ℝ) • u
  have hv : dot v v = 1 := by unfold v; rw [dot_smul, dot_comm, dot_smul, hu]; norm_num
  have he (x : V n) : dot v x = -dot u x := by
    unfold v
    rw [dot_comm, dot_smul, dot_comm]
    ring
  have htail (a : V n) (ha : dot a a = 1) : tailMoment f a 20 ≤ 64 := by
    have h := tail_moment_bound hmid hf hc ha hj (le_refl (20:ℝ))
    linarith [survival_small hf ha hj (le_refl (20:ℝ))]
  let g (a : V n) := fun x => dot a x ^ 2 * (half a 20).indicator f x
  have hi (a : V n) : Integrable (g a) := tail_int hf hc a 20
  have hg : Integrable (fun x => g u x + g v x) := (hi u).add (hi v)
  have hb : Integrable (fun x => 400 * f x + (g u x + g v x)) :=
    (hf.integrable.const_mul _).add hg
  refine (integral_mono (continuous_int (g := fun x => dot u x ^ 2)
    ((dot_cont u).pow 2) hf.integrable hc) hb ?_).trans ?_
  · intro x
    have h0 := hf.nonneg x
    simp only [g, half, indicator, mem_ofPred_eq, he, neg_sq]
    by_cases h1 : 20 < dot u x <;> by_cases h2 : 20 < -dot u x <;>
      simp only [h1,h2,↓reduceIte] <;>
      first | linarith [mul_nonneg (sq_nonneg (dot u x)) h0] |
        nlinarith [mul_le_mul_of_nonneg_right (show dot u x ^ 2 ≤ 400 by nlinarith) h0]
  · rw [integral_add (hf.integrable.const_mul _) hg, integral_const_mul, hf.mass,
      integral_add (hi u) (hi v)]
    have h1 : (∫ x, g u x) ≤ 64 := htail u hu
    have h2 : (∫ x, g v x) ≤ 64 := htail v hv
    linarith


end Linear
end Diagonal
