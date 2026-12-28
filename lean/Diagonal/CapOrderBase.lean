-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapExistence
public import Diagonal.EnvelopeRetention
public import Diagonal.CapScale
public import Diagonal.MatchRows
public import Diagonal.EnvelopeDet

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}


abbrev raw (n : ℕ) (s : ℝ) := uniform (twoCaps n s)
abbrev M (n : ℕ) (s : ℝ) := (3:ℝ) • cov (raw n s)

def tail (n : ℕ) (s : ℝ) := ∫ x in {x : V n | s < |diagProj x|}, cube n x
def defect (D : Sq n) := (∑ i, ∑ j, (1 - D) i j) / n
def R (n : ℕ) (s : ℝ) :=
  ∫ x in (twoCaps n s)ᶜ, cube n x * (3 * diagProj x ^ 2 - 1)
def T (n : ℕ) (s : ℝ) :=
  ∫ x in (twoCaps n s)ᶜ, cube n x * (∑ i, (3 * (x i)^2 - 1))

variable {s p : ℝ}

theorem mass_cut (hs : 0 < s) :
    (∫ x in (twoCaps n s)ᶜ, cube n x) = tail n s := by
  have hm : MeasurableSet {x : V n | s < |diagProj x|} :=
    measurableSet_lt measurable_const (by unfold diagProj; fun_prop)
  rw [tail, ← integral_indicator hm, ← integral_indicator (caps_body n hs).1.1.measurableSet.compl]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases h : x ∈ Q n
  · simp [Set.indicator,twoCaps,h]
  · simp [Set.indicator, cube_off_Q x h]

theorem tv_eq (hs : 0 < s) (hp : tail n s = p) :
    tv (raw n s) (cube n) = p := by
  rw [Envelope.tv_cut (caps_body n hs).1 (fun _ hx => hx.1), mass_cut hs, hp]

theorem vol_eq (hs : 0 < s) (hp : tail n s = p) :
    volume.real (twoCaps n s) = (1-p) * 2 ^ n := by
  have h := integral_add_compl (caps_body n hs).1.1.measurableSet (cube_isLaw n).integrable
  have he : (∫ x in twoCaps n s, cube n x) = volume.real (twoCaps n s) * ((2:ℝ)^n)⁻¹ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_congr_fun (caps_body n hs).1.1.measurableSet (fun _ hx => cube_eq_on hx.1)
  rw [he, mass_cut hs, hp, (cube_isLaw n).mass, ← div_eq_mul_inv] at h
  exact (div_eq_iff (by positivity : (2:ℝ)^n ≠ 0)).mp (by linarith)

theorem gap_eq (hs : 0 < s) (hp : tail n s = p) (hp' : p < 1) :
    G (raw n s) = 2 * Real.log (1-p) - Real.log (M n s).det := by
  have hh := (caps_body n hs).1
  rw [G, body_entropy hh, vol_eq hs hp, Real.log_mul (by linarith) (by positivity),
    Real.log_pow, M, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (by positivity) hh.isLaw.cov_posDef.det_pos.ne', Real.log_pow,
    show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  ring

theorem moment_eq (hs : 0 < s) (hp : tail n s = p) (i j : Fin n) :
    (∫ x in (twoCaps n s)ᶜ, cube n x * (3*x i*x j - (1 : Sq n) i j)) =
      (1-p) * (1 - M n s) i j := by
  rw [Envelope.deleted_moment (caps_body n hs) (fun _ hx => hx.1), tv_eq hs hp]
  simp only [M, raw, Matrix.sub_apply]
  ring

theorem trace_eq (hs : 0 < s) (hp : tail n s = p) :
    T n s = (1-p) * (1 - M n s).trace := by
  simp only [T, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    (Envelope.cube_test (g := fun x : V n => 3*x i^2-1) (by fun_prop)).integrableOn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Matrix.one_apply_eq, sq, mul_assoc] using moment_eq hs hp i i

theorem projection_eq (hn : 0 < n) (hs : 0 < s) (hp : tail n s = p) :
    R n s = (1-p) * defect (M n s) := by
  let g (i j : Fin n) (x : V n) := cube n x * (3*x i*x j - (1 : Sq n) i j)
  have hi (i j) : Integrable (g i j) :=
    Envelope.cube_test (g := fun x : V n => 3*x i*x j - (1 : Sq n) i j) (by fun_prop)
  have hg (x : V n) : cube n x * (3 * diagProj x ^ 2 - 1) = (∑ i, ∑ j, g i j x) / n := by
    simp only [g, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum, diagProj, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
  simp only [R, hg, defect, mul_div_assoc', Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => hi i j)).integrableOn)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).integrableOn)]
  exact Finset.sum_congr rfl fun j _ => moment_eq hs hp i j

theorem projection_lower (hs : 0 < s) (hp : tail n s = p) :
    p * (3*s^2 - 1) ≤ R n s := by
  rw [← hp, ← mass_cut hs, ← integral_mul_const]
  apply setIntegral_mono_on ((cube_isLaw n).integrable.mul_const _).integrableOn
    (Envelope.cube_test (g := fun x : V n => 3 * diagProj x ^ 2 - 1)
      (by unfold diagProj; fun_prop)).integrableOn (caps_body n hs).1.1.measurableSet.compl
  intro x hx
  by_cases h : x ∈ Q n
  · have h' : s < |diagProj x| := lt_of_not_ge fun h' => hx ⟨h,h'⟩
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (diagProj x)]) ((cube_isLaw n).nonneg x)
  · simp [cube_off_Q x h]

theorem trace_upper (hs : 0 < s) (hp : tail n s = p) :
    T n s ≤ p * (2*n) := by
  rw [← hp, ← mass_cut hs, ← integral_mul_const]
  apply setIntegral_mono_on (Envelope.cube_test
    (g := fun x : V n => ∑ i, (3 * (x i)^2 - 1)) (by fun_prop)).integrableOn
    ((cube_isLaw n).integrable.mul_const _).integrableOn (caps_body n hs).1.1.measurableSet.compl
  intro x _
  by_cases h : x ∈ Q n
  · apply mul_le_mul_of_nonneg_left _ ((cube_isLaw n).nonneg x)
    calc
      _ ≤ ∑ _i : Fin n, (2:ℝ) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_abs (x i), h i, abs_nonneg (x i)]
      _ = 2 * n := by simp [mul_comm]
  · simp [cube_off_Q x h]

theorem tv_map (A B : Frame n) (g : Density n) :
    tv (transform A 0 g) (reference B) = tv g (reference (B.trans A.symm)) := by
  have he : transform A.symm 0 (transform A 0 g) = g := Match.map_cancel A.symm g
  rw [← Match.map_tv A.symm, Match.map_ref, he]

theorem d_map_le (A : Frame n) (g : Density n) :
    d g ≤ d (transform A 0 g) := by
  let _ : Nonempty (Frame n) := ⟨Envelope.identityFrame n⟩
  exact le_ciInf fun B => (Match.d_le_reference _ _).trans_eq (tv_map A B g).symm

theorem d_map (A : Frame n) (g : Density n) :
    d (transform A 0 g) = d g := by
  have h := d_map_le A.symm (transform A 0 g)
  have he : transform A.symm 0 (transform A 0 g) = g := Match.map_cancel A.symm g
  rw [he] at h
  exact le_antisymm h (d_map_le A g)

end Diagonal.Transition.CapOrder
