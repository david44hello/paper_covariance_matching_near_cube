-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsMatrix
public import Diagonal.LinearPerturb
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {n : ℕ} {B κ H K : ℝ} {h : ℝ → ℝ} {f : Density n}

open Linear (moment test dot)

theorem first (t : Test h H) (hf : IsLaw f) (ho : OnCube f) (v : V n) :
    moment (test h v) f = ∑ i, v i * Affinity.average f h i := by
  simp only [moment, test, dot, Finset.sum_mul, mul_assoc,Affinity.average]
  rw [integral_finsetSum _ fun i _ => (test_int hf ho t.toBoundedTest i).const_mul (v i)]
  simp_rw [integral_const_mul]

theorem quadratic (t : Test h H) (hf : IsLaw f) (ho : OnCube f) (v : V n) :
    moment (fun x => test h v x ^ 2) f = ∑ i, ∑ j, v i * v j * raw f h i j := by
  let a := fun (i j : Fin n) (x : V n) => h (x i) * h (x j) * f x
  have hi (i j) : Integrable (a i j) :=
    Linear.continuous_int ((t.cont.comp (continuous_apply i)).mul
      (t.cont.comp (continuous_apply j))) hf.integrable ho
  have he (x : V n) : test h v x ^ 2 * f x =
      ∑ i, ∑ j, v i * v j * a i j x := by
    simp only [test,dot,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold a; ring
  unfold moment
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hi i j).const_mul (v i * v j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul (v i * v j)]
  simp only [integral_const_mul,a,raw]

theorem cube_quadratic (t : Test h H) (v : V n) :
    moment (fun x => test h v x ^ 2) (cube n) = variance h * dot v v := by
  rw [quadratic t (cube_isLaw n) (Linear.cube_off _) v,dot,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i, t.cube_diag, mul_comm]
  · exact fun j _ hji => by rw [t.cube_cross _ _ hji.symm, mul_zero]
  · simp

theorem quadratic_bound (t : Test h H) (hf : IsLaw f) (ho : OnCube f)
    {c : ℝ} (hc : 0 ≤ c)
    (hm : (∑ i, ∑ j, (raw f h i j - raw (cube n) h i j)^2) ≤ c^2) (v : V n) :
    |moment (fun x => test h v x ^ 2) f -
      moment (fun x => test h v x ^ 2) (cube n)| ≤ c * dot v v := by
  rw [quadratic t hf ho, quadratic t (cube_isLaw n) (Linear.cube_off _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => v p.1 * v p.2) (fun p => raw f h p.1 p.2 - raw (cube n) h p.1 p.2)
  simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at hcs
  have hd : 0 ≤ dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hc hd)
  rw [sq_abs, mul_pow, dot, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine hcs.trans ?_
  rw [mul_comm (c^2), sq (∑ i, v i * v i)]
  simp only [sq] at *
  exact mul_le_mul_of_nonneg_left hm (mul_self_nonneg _)

theorem first_bound (t : Test h H) (hf : IsLaw f) (ho : OnCube f)
    {c : ℝ} (hm : (∑ i, |Affinity.average f h i - mean f i|) ≤ c)
    (v : V n) (hv : dot v v = 1) :
    |moment (test h v) f - Linear.proj v f| ≤ c := by
  rw [first t hf ho,Linear.proj,dot,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hm)
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : v i * v i ≤ 1 := (Finset.single_le_sum (s := Finset.univ)
    (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hv.le
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_abs (v i)])

/-- The comparison data needed by both the tilt argument and the section argument. -/
structure Control (K : ℝ) (h : ℝ → ℝ) : Prop where
  one : 1 ≤ K
  scalar : Linear.Scalar K
  base : variance h ≤ K
  compare : ∀ {m : ℕ} (f : Density m), IsLaw f → OnCube f → Pair f (1/2) →
    K * Z f ≤ 1 →
    (∑ i, |Affinity.average f h i - mean f i|) ≤ K * Z f ∧
    (∑ i, ∑ j, (raw f h i j - raw (cube m) h i j)^2) ≤ (K * Z f)^2

theorem control (t : Test h H) (hs : Scalar κ) (hk : 0 < κ)
    (hb : 4 ≤ B) (hm : MarginalExpansion B) (hr : RectangleInputs B h) :
    ∃ K : ℝ, Control K h := by
  obtain ⟨d,C,hd,hC,he⟩ := estimate_of_rectangles (ρ := 1/2) t hs hk hb hm hr
  let L := 1 + (B - 3)/κ
  have hL : 0 < L := by
    have : 0 < B - 3 := by linarith
    unfold L
    positivity
  let K := 1 + H^2 + 1/κ + L/d + C*L
  have hK : 1 ≤ K ∧ H^2 ≤ K ∧ 1/κ ≤ K ∧ L/d ≤ K ∧ C*L ≤ K := by
    have h₁ : 0 < 1/κ := by positivity
    have h₂ : 0 < L/d := by positivity
    have h₃ : 0 < C*L := by positivity
    unfold K
    constructor
    · linarith [sq_nonneg H]
    exact ⟨by linarith,by linarith [sq_nonneg H],by linarith [sq_nonneg H],by linarith [sq_nonneg H]⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := hK
  have hscalar : Linear.Scalar K := by
    intro m f hf ho
    have hz := scalar_sum hs hf ho
    have hn := (mul_nonneg hk.le (sq_nonneg _)).trans hz
    apply le_trans _ (mul_le_mul_of_nonneg_right h3 hn)
    rw [one_div,inv_mul_eq_div,le_div_iff₀' hk]
    exact hz
  refine ⟨K,h1,hscalar,t.variance_le.trans h2,?_⟩
  intro m f hf ho hp hz
  have hn := Linear.Scalar.nonneg hscalar h1 hf ho
  have hl : L * Z f ≤ d := by
    have ha := (mul_le_mul_of_nonneg_right h4 hn).trans hz
    rw [div_mul_eq_mul_div, div_le_iff₀ hd,one_mul] at ha
    exact ha
  have hz' : z B f ≤ L * Z f := z_le hs hk hb hf ho
  obtain ⟨ha,hb'⟩ := he f hf ho hp (hz'.trans hl)
  have hc : C * z B f ≤ K * Z f := by
    refine (mul_le_mul_of_nonneg_left hz' hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 hn
  exact ⟨ha.trans hc, hb'.trans (pow_le_pow_left₀ (mul_nonneg hC.le (z_nonneg hs hk hb hf ho)) hc 2)⟩

theorem Control.linear (c : Control K h) (t : Test h H) : Linear.Tests K h := by
  refine ⟨t.cont,?_,?_⟩
  · intro m v hv
    rw [cube_quadratic t,hv,mul_one]
    exact c.base
  intro m f hf ho hp hz v hv
  obtain ⟨ha,hb⟩ := c.compare f hf ho hp hz
  have hn := mul_nonneg (zero_le_one.trans c.one) (Linear.Scalar.nonneg c.scalar c.one hf ho)
  refine ⟨first_bound t hf ho ha v hv, ?_⟩
  simpa only [hv,mul_one] using quadratic_bound t hf ho hn hb v

theorem linear_tests (t : Test h H) (hs : Scalar κ) (hk : 0 < κ)
    (hb : 4 ≤ B) (hm : MarginalExpansion B) (hr : RectangleInputs B h) :
    ∃ (K : ℝ) (h : ℝ → ℝ), 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K h := by
  obtain ⟨K,c⟩ := control t hs hk hb hm hr
  exact ⟨K,h,c.one,c.scalar,c.linear t⟩

end Diagonal.CompactTests

