-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsJoint
public import Diagonal.QuadraticMGF

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open QuadraticMGF
variable {S : Set (V n)}

theorem frac_nn (S : Set (V n)) : 0 ≤ fraction S := by unfold fraction; positivity

theorem frac_sqrt (hs : S ⊆ Q n) : fraction S ≤ Real.sqrt (fraction S) := by
  have hu : fraction S ≤ 1 := by
    have h := measureReal_mono (μ := volume) hs (Q_body _).1.measure_lt_top.ne
    rw [volume_Q] at h
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt (frac_nn _),sq]
                           exact mul_le_of_le_one_right (frac_nn _) hu) (Real.sqrt_nonneg _)

theorem avg_const (S : Set (V n)) (c : ℝ) : avg S (fun _ => c) = fraction S * c := by
  rw [avg,setIntegral_const,smul_eq_mul,fraction]
  ring

theorem avg_add (hs : S ⊆ Q n) {f g : Density n} (hf : Continuous f) (hg : Continuous g) :
    avg S (fun x => f x + g x) = avg S f + avg S g := by
  unfold avg
  rw [integral_add (int_c hs hf) (int_c hs hg),add_mul]

theorem avg_mono (hs : S ⊆ Q n) (hm : MeasurableSet S)
    {f g : Density n} (hf : Continuous f) (hg : Continuous g) (he : ∀ x ∈ S, f x ≤ g x) :
    avg S f ≤ avg S g := by
  unfold avg
  exact mul_le_mul_of_nonneg_right
    (integral_mono_ae (int_c hs hf) (int_c hs hg) ((ae_restrict_mem hm).mono he))
    (by positivity)

/-- A second moment bound for the positive part from one exponential moment.
Use the dual form of Cauchy with the square root of the retained fraction. -/
theorem avg_exp (hs : S ⊆ Q n) {g : Density n} (hg : Continuous g)
    (he : (∫ x, Real.exp (g x) * cube n x) ≤ 2) :
    avg S g ≤ 3 * Real.sqrt (fraction S) := by
  let r := Real.sqrt (fraction S)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = fraction S := Real.sq_sqrt (frac_nn _)
  rcases hr.eq_or_lt with hz|hp
  · have h0 : volume S = 0 := by
      by_contra hne
      have hpos : 0 < volume.real S := ENNReal.toReal_pos hne
        ((measure_mono hs).trans_lt (Q_body _).1.measure_lt_top).ne
      have : 0 < r := by unfold r fraction; positivity
      exact this.ne hz
    rw [avg,Measure.restrict_eq_zero.mpr h0, integral_zero_measure,zero_mul]
    positivity
  have hpt (x : V n) : r * g x ≤ 1 + r^2 * Real.exp (g x) := by
    have hex : Real.exp (g x / 2) ^ 2 = Real.exp (g x) := by
      rw [sq, ← Real.exp_add, add_halves]
    have hh := sq_nonneg (1 - r * Real.exp (g x/2))
    nlinarith only [hh, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g x/2)) hr,
      congrArg (fun z => r^2 * z) hex,hr]
  have hi := int_c hs hg
  have hi' := int_c hs hg.rexp
  have hc := int_c (g := fun _ => (1:ℝ)) hs continuous_const
  have h := integral_mono (hi.const_mul r) (hc.add (hi'.const_mul (r^2))) hpt
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hc (hi'.const_mul _), integral_const_mul,
    setIntegral_const, smul_eq_mul, mul_one] at h
  have h1 := setIntegral_mono_set (int_c (Subset.refl (Q n)) hg.rexp)
    (Eventually.of_forall fun x => (Real.exp_pos _).le) (Eventually.of_forall hs)
  rw [cube_avg (fun x => Real.exp (g x))] at he
  have h2 := (mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity)).trans he
  apply le_of_mul_le_mul_left _ hp
  change r * avg S g ≤ r * (3*r)
  unfold avg
  unfold fraction at hr2
  linarith only [hr2, mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
    mul_le_mul_of_nonneg_right h (show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity)]

theorem lin_second (hs : S ⊆ Q n) {u : V n} (hu : (∑ j, (u j)^2) ≤ 1) :
    avg S (fun x => (lin u x)^2) ≤ 24 * Real.sqrt (fraction S) := by
  have h := avg_exp hs (((lin_cont u).pow 2).div_const 8) (linear_square hu)
  simp only [avg, integral_div,Pi.pow_apply] at h
  dsimp only [avg]
  linarith

theorem frob_entry (A : Mat n) (i j : Fin n) : |A i j| ≤ frob A := by
  apply le_of_sq_le_sq _ (show 0 ≤ frob A from Real.sqrt_nonneg _)
  rw [sq_abs,frob_sq]
  exact (Finset.single_le_sum (f := fun k => (A i k)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ k, (A l k)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem score_smul (c : ℝ) (A : Mat n) (x : V n) :
    scoreAt (c • A) x = c * scoreAt A x := by
  simp [scoreAt,Finset.mul_sum,mul_assoc]

theorem avg_quadratic (hs : S ⊆ Q n) (A : Mat n) :
    avg S (scoreAt A) ≤ 144 * frob A * Real.sqrt (fraction S) := by
  have hn : 0 ≤ frob A := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with hz|hp
  · have he : A = 0 := by
      ext i j
      exact abs_nonpos_iff.mp ((frob_entry A i j).trans_eq hz.symm)
    simp [he,scoreAt,avg,frob]
  let B := (frob A)⁻¹ • A
  have hb : frob B = 1 := by
    have h : frob B ^ 2 = 1 := by
      rw [frob_sq]
      simp only [B,Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← frob_sq]
      rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]
    nlinarith [show 0 ≤ frob B from Real.sqrt_nonneg _]
  have hh := avg_exp hs ((score_cont B).div_const 48) (score_mgf hb)
  simp only [B,score_smul,avg,integral_div,integral_const_mul] at hh
  have h1 := mul_le_mul_of_nonneg_left hh hp.le
  simp only [← mul_assoc, ← mul_div_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h1
  unfold avg
  linarith only [h1]

theorem avg_density (hS : Body S) (g : Density n) :
    avg S g = fraction S * ∫ x, g x * uniform S x := by
  have he : (fun x => g x * uniform S x) =
      S.indicator (fun x => g x * (volume.real S)⁻¹) := by
    funext x
    by_cases h : x ∈ S <;> simp [uniform,h]
  rw [he,integral_indicator hS.1.measurableSet,integral_mul_const,avg,fraction]
  have hp := hS.volume_pos
  field_simp

/-- The signed transverse trace uses the scalar variance inequality on
the retained law and a square exponential moment in its centroid direction. -/
theorem avg_trace (hs : S ⊆ Q n) (hc : IsClosed S) (hv : Convex ℝ S) :
    avg S Affinity.score ≤ 72 * Real.sqrt (fraction S) := by
  by_cases hp : 0 < volume S
  case neg =>
    rw [avg,Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp (le_of_not_gt hp)),
      integral_zero_measure,zero_mul]
    positivity
  have hS : Body S := ⟨(Q_body _).1.of_isClosed_subset hc hs, hv,
    (hv.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hp⟩
  let f := uniform S
  have hf : IsLaw f := hS.isLaw
  have ho : OnCube f := fun x hx => indicator_of_notMem (mt (@hs x) hx) _
  have hz : 0 ≤ Affinity.z 3 f := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h := OneDim.scalar f hf ho i
    unfold Affinity.zi
    nlinarith [sq_nonneg (mean f i)]
  rw [Affinity.score_z hf ho] at hz
  obtain ⟨u,hu,he⟩ := Affinity.direction (mean f)
  have hu' : (∑ j, u j ^ 2) ≤ 1 := by
    exact (Real.sqrt_le_iff.mp hu).2.trans (by norm_num)
  let m := meanNorm f
  have hmean : (∫ x, lin u x * f x) = m := (Affinity.L_int hf ho u).2.trans he
  have hint : Integrable (fun x => (lin u x)^2 * f x) := by
    have hi : IntegrableOn (fun x => (lin u x)^2 * (volume.real S)⁻¹) S :=
      (int_c hs ((lin_cont u).pow 2)).mul_const (volume.real S)⁻¹
    refine (hi.integrable_indicator hc.measurableSet).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S <;> simp [f,uniform,hx]
  have h := integral_mono (((Affinity.L_int hf ho u).1.const_mul (2*m)))
    (hint.add (hf.integrable.const_mul (m^2))) (by
      intro x
      change 2*m * (lin u x * f x) ≤ (lin u x)^2 * f x + m^2*f x
      nlinarith only [mul_nonneg (sq_nonneg (lin u x - m)) (hf.nonneg x)])
  simp only [Pi.add_apply] at h
  change (∫ x, 2*m * (lin u x * f x)) ≤ _ at h
  rw [integral_const_mul, hmean, integral_add hint (hf.integrable.const_mul _),
    integral_const_mul, hf.mass] at h
  have ht : (∫ x, Affinity.score x * f x) ≤ 3 * ∫ x, (lin u x)^2 * f x := by
    unfold m at h
    linarith
  have hl := lin_second hs hu'
  rw [avg_density hS] at hl ⊢
  change fraction S * (∫ x, (lin u x)^2 * f x) ≤ _ at hl
  change fraction S * (∫ x, Affinity.score x * f x) ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left ht (frac_nn S)]

end Diagonal.Match.Shells
