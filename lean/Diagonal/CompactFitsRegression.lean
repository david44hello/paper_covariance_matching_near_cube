-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsAnchor
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {v : ∀ _ : Fin (n+1), V n} {j : Fin n}

theorem avg_bound {m : ℕ} {g : Density m} (hf : IsLaw g) (ho : OnCube g)
    (hh : BoundedTest h H) (i : Fin m) : |Affinity.average g h i| ≤ H := by
  have hi := test_int hf ho hh i
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs (hf.integrable.const_mul H) ?_).trans_eq ?_)
  · intro x
    change |h (x i) * g x| ≤ H*g x
    by_cases hx : x ∈ Q m
    · rw [abs_mul,abs_of_nonneg (hf.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hh.bdd _ (hx i)) (hf.nonneg _)
    simp [ho x hx]
  rw [integral_const_mul,hf.mass,mul_one]

theorem avg_one (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H) (k : Fin (n+1)) :
    mixed f (fun _ => 1) h i k = 0 := by
  simp only [mixed,one_mul,sub_mul]
  rw [integral_sub (test_int hf ho hh k) (hf.integrable.const_mul _),integral_const_mul,
    hf.mass,mul_one]
  exact sub_self _

theorem test_one : BoundedTest (fun _ => 1) 1 :=
  ⟨continuous_const,one_pos,fun _ _ => (abs_one).le⟩

theorem error_eval (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    {U : ℝ → ℝ} (hu : BoundedTest U K) (v : ∀ _ : Fin (n+1), V n)
    (i : Fin (n+1)) (j : Fin n) :
    Eval (fun t => U t * errors f h v i j t * marginal f i t)
      (mixed f U h i (i.succAbove j) - v i j * mixed f U id i i) := by
  convert (mixed_integral hf ho hu hh i j).add ((mixed_diag hf ho hu i).mul (-v i j)) using 1
  · ext t
    unfold errors
    ring
  ring

theorem error_zero (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (v : ∀ _ : Fin (n+1), V n) (i : Fin (n+1)) (j : Fin n) :
    Eval (fun t => errors f h v i j t * marginal f i t) 0 := by
  have he := error_eval hf ho hh test_one v i j
  simp only [one_mul,avg_one hf ho hh,avg_one hf ho id_test,mul_zero,sub_zero] at he
  exact he

theorem sq_int {u w : ℝ → ℝ} (hi : Integrable (fun x => u x * w x)) (hw : Integrable w)
    (hn : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 < w x → |u x| ≤ C) :
    Integrable (fun x => w x * u x ^ 2) := by
  have he : (fun x => w x * u x ^ 2) = fun x => (u x * w x)^2 / w x := by
    ext x
    by_cases h : w x = 0
    · simp [h]
    field_simp
  have hm : AEStronglyMeasurable (fun x => w x * u x ^ 2) volume := by
    rw [he]
    exact ((hi.aemeasurable.pow_const 2).div hw.aemeasurable).aestronglyMeasurable
  refine (hw.const_mul (C^2)).mono' hm (Eventually.of_forall fun x => ?_)
  change ‖w x * u x ^ 2‖ ≤ C^2 * w x
  rcases (hn x).eq_or_lt with h|h
  · simp [← h]
  rw [Real.norm_of_nonneg (by positivity),mul_comm]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hb x h) 2
  rw [sq_abs] at hh
  exact mul_le_mul_of_nonneg_right hh h.le

theorem support_marg (ho : OnCube f) {t : ℝ} (h : 0 < marginal f i t) : |t| ≤ 1 := by
  by_contra hn
  have hz := marginal_line ho i t
  simp [line,hn] at hz
  linarith

theorem error_int (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (v : ∀ _ : Fin (n+1), V n) (i : Fin (n+1)) (j : Fin n) :
    Integrable (fun t => marginal f i t * errors f h v i j t ^ 2) := by
  refine sq_int (C := H+H+|v i j| * 2) (error_zero hf ho hh v i j).1
    (marginal_integrable hf i) (marginal_nonneg hf i) ?_
  intro x hx
  obtain ⟨ha,hb⟩ := cond_law hf ho i x hx
  unfold errors
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (avg_bound ha hb hh j)
      (avg_bound hf ho hh (i.succAbove j)))) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by linarith [support_marg ho hx,mean_abs hf ho i])) (abs_nonneg _)

def tiltRow (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) := tilt (curve f i h)

theorem anchor_int (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (i : Fin (n+1)) (j : Fin n) :
    Integrable (fun t => marginal f i t * (remainder (curve f i h) t j) ^ 2) := by
  let b := Affinity.average f h (i.succAbove j) - curve f i h 0 j - tiltRow f h i j * mean f i
  have he (t : ℝ) : remainder (curve f i h) t j = errors f h (tiltRow f h) i j t + b := by
    simp only [remainder,curve,tiltRow,Pi.sub_apply,b,errors]
    ring
  have hi : Integrable (fun t => remainder (curve f i h) t j * marginal f i t) := by
    simp_rw [he,add_mul]
    exact (error_zero hf ho hh _ _ _).1.add ((marginal_integrable hf i).const_mul _)
  refine sq_int (C := H+|curve f i h 0 j|+|tiltRow f h i j|) hi
    (marginal_integrable hf i) (marginal_nonneg hf i) ?_
  intro x hx
  obtain ⟨ha,hb⟩ := cond_law hf ho i x hx
  simp only [remainder,Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (avg_bound ha hb hh j) le_rfl)) ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (support_marg ho hx)

theorem least (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (v : ∀ _ : Fin (n+1), V n) (i : Fin (n+1)) (j : Fin n)
    (hv : v i j = tiltRow f h i j ∨
      mixed f id h i (i.succAbove j) = v i j * mixed f id id i i) :
    Affinity.energy f h v i j ≤
      ∫ t, marginal f i t * remainder (curve f i h) t j ^ 2 := by
  let b := Affinity.average f h (i.succAbove j) - curve f i h 0 j - v i j * mean f i
  let a := v i j - tiltRow f h i j
  have he (t : ℝ) : remainder (curve f i h) t j = errors f h v i j t + b + a*t := by
    simp only [remainder,curve,tiltRow,Pi.sub_apply,a,b,errors]
    ring
  have h0 := (error_zero hf ho hh v i j).mul (2*b)
  have h1 := (error_eval hf ho hh id_test v i j).mul (2*a)
  have hz : 2*a*(mixed f id h i (i.succAbove j) - v i j * mixed f id id i i) = 0 := by
    rcases hv with h|h
    · simp [a,h]
    simp [h]
  have h2 := h0.add h1
  rw [hz,mul_zero,add_zero] at h2
  have h3 : Eval (fun t => marginal f i t * errors f h v i j t ^ 2)
      (Affinity.energy f h v i j) := ⟨error_int hf ho hh v i j,rfl⟩
  have h4 := h3.add h2
  rw [add_zero] at h4
  rw [← h4.2]
  refine integral_mono h4.1 (anchor_int hf ho hh i j) ?_
  intro t
  dsimp only [id_eq]
  rw [he]
  linarith only [mul_nonneg (marginal_nonneg hf i t) (sq_nonneg (b+a*t))]

def errorMass (f : Density (n+1)) (h : ℝ → ℝ) (i : Fin (n+1)) (t : ℝ) :=
  marginal f i t * N (remainder (curve f i h) t)^2

theorem mass_formula (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H) (i : Fin (n+1)) :
    Integrable (errorMass f h i) ∧
      (∫ x, errorMass f h i x) =
      ∑ j, ∫ t, marginal f i t * (remainder (curve f i h) t j) ^ 2 := by
  unfold errorMass
  simp only [N_sq,Finset.mul_sum]
  exact ⟨integrable_finsetSum _ fun j _ => anchor_int hf ho hh i j,
    integral_finsetSum _ fun j _ => anchor_int hf ho hh i j⟩

theorem regression (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (v : ∀ _ : Fin (n+1), V n)
    (hv : ∀ i j, v i j = tiltRow f h i j ∨ mixed f id h i (i.succAbove j) =
      v i j * mixed f id id i i) (hB : (∑ i, ∫ x, errorMass f h i x) ≤ B) :
    Regression f h v B := by
  refine ⟨error_int hf ho hh v,(Finset.sum_le_sum fun i _ => ?_).trans hB⟩
  rw [(mass_formula hf ho hh i).2]
  exact Finset.sum_le_sum fun j _ => least hf ho hh v i j (hv i j)

end Diagonal.CompactFits

