-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsBump
public import Diagonal.LinearTests
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {n : ℕ} {B κ H A d ρ : ℝ} {h : ℝ → ℝ}

def variance (h : ℝ → ℝ) := ∫ x, h x ^ 2 * line x

theorem Test.variance_le (t : Test h H) : variance h ≤ H^2 := by
  have hi := line_int t.square.cont
  have he := integral_mono hi (line_integrable.const_mul (H^2))
    (show (fun x => h x^2 * line x) ≤ fun x => H^2 * line x from by
      intro x
      by_cases hx : |x| ≤ 1
      · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (t.square.bdd _ hx))
          (by simp [line,hx])
      simp [line,hx])
  simpa [variance,integral_const_mul,line_mass] using he

theorem cube_marginal (i : Fin (n+1)) : marginal (cube (n+1)) i = line := by
  ext x
  simp only [marginal, sectionAt, cube_split, integral_const_mul, Affinity.cube_mass, mul_one]

theorem Test.cube_avg (t : Test h H) (i : Fin n) : Affinity.average (cube n) h i = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have he := eval_coordinate (cube_isLaw _) (Linear.cube_off _) t.toBoundedTest i
    rw [cube_marginal] at he
    exact he.2.symm.trans t.zero.2

theorem Test.cube_diag (t : Test h H) (i : Fin n) :
    raw (cube n) h i i = variance h := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have he := eval_coordinate (cube_isLaw _) (Linear.cube_off _) t.square i
    rw [cube_marginal] at he
    simpa only [raw,variance,Affinity.average,sq] using he.2.symm

theorem Test.cube_cross (t : Test h H) (i j : Fin n) (hij : i ≠ j) :
    raw (cube n) h i j = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let G := fun x : V (m+1) => h (x i) * h (x (i.succAbove k)) * cube (m+1) x
    have hi : Integrable G := Linear.continuous_int
      ((t.cont.comp (continuous_apply i)).mul (t.cont.comp (continuous_apply _)))
      (cube_isLaw _).integrable (Linear.cube_off _)
    have he (x : ℝ) (y : V m) : sectionAt G i x y =
        h x * line x * (h (y k) * cube m y) := by
      simp [G,sectionAt,cube_split]
      ring
    change (∫ x, G x) = 0
    have hz : (∫ y : V m, h (y k) * cube m y) = 0 := t.cube_avg k
    simp_rw [integrate_split hi i, he, integral_const_mul, hz, mul_zero, integral_zero]

/-- The slope contribution to the diagonal vanishes because the square is even. -/
theorem Test.diagonal (t : Test h H) {f : Density (n+1)}
    (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1))
    (E : Expansion (marginal f i) A d) (hd : A*d ≤ (1/16)^2) :
    |raw f h i i - raw (cube (n+1)) h i i| ≤ H^2 * 8 * A * d := by
  have he := eval_minus (eval_coordinate hf ho t.square i)
    ((show Eval (fun x => h x^2 * line x) (variance h) from ⟨line_int t.square.cont,rfl⟩).add
      (t.even_sq.mul E.slope))
  simp only [mul_zero, add_zero] at he
  have ht : Eval line 1 := ⟨line_integrable,line_mass⟩
  have hu : Eval (fun x => line x * E.u x) (∫ x, line x * E.u x) := ⟨E.integrable,rfl⟩
  have hr := ((ht.mul (5*A*d)).add (hu.mul 3)).mul (H^2)
  rw [t.cube_diag, show raw f h i i = Affinity.average f (fun x => h x^2) i by simp [raw,Affinity.average,sq],
    ← he.2, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _)
    (le_trans (integral_mono_ae he.1.norm hr.1 ?_) ?_)
  · filter_upwards [volume.ae_ne (1:ℝ), volume.ae_ne (-1:ℝ)] with x hx1 hx2
    by_cases hx' : |x| ≤ 1
    · have hx0 : |x| < 1 := by
        rw [abs_le] at hx'
        exact abs_lt.mpr ⟨lt_of_le_of_ne hx'.1 hx2.symm,lt_of_le_of_ne hx'.2 hx1⟩
      have hlin : |2 * marginal f i x - (1 + E.slope*x)| ≤ 5*A*d + 3*E.u x := by
        have h1 := abs_le.mp (E.linearize hd hx0)
        have h2 := abs_le.mp E.height
        rw [abs_le]
        constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
      have hm := mul_le_mul (t.square.bdd x hx') hlin (abs_nonneg _) (sq_nonneg H)
      rw [← abs_mul, abs_le] at hm
      simp only [line, ite_eq_left hx', Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith only [hm.1,hm.2]
    have hz := marginal_line ho i x
    simp [line,hx'] at hz
    simp [line,hx',← hz]
  rw [hr.2]
  linarith only [mul_le_mul_of_nonneg_left E.residual (sq_nonneg H)]

def Rectangles (B ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      rows (entry f h) ≤ C * z B f ∧
      ∃ b X : Fin (m+1) → Fin (m+1) → ℝ, rows b ≤ C * z B f ∧
        ∀ i j, i ≠ j → 0 ≤ X i j ∧ X i j ≤ C * (zi B f i + b i j ^ 2) ∧
          1/C ≤ raw f mid i j ∧
          |raw f h i j * raw f mid i j - kh f h i j * kh f h j i| ≤
            C * Real.sqrt (X i j * X j i)

theorem rectangles_half : Rectangles B (1/2) h ↔ RectangleInputs B h := Iff.rfl

/-- The matrix and the first moments use the same threshold and constant.
We control the stronger ℓ¹ norm on first moments for §12. -/
def Estimate (B ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density m), IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      (∑ i, |Affinity.average f h i - mean f i|) ≤ C * z B f ∧
      (∑ i, ∑ j, (raw f h i j - raw (cube m) h i j)^2) ≤ (C * z B f)^2


theorem sumsq_le {v : V n} {c : ℝ} (h : (∑ i, |v i|) ≤ c) :
    (∑ i, v i ^ 2) ≤ c^2 := by
  have he := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
    (fun i _ => abs_nonneg _)
  simp only [sq_abs] at he
  exact he.trans (pow_le_pow_left₀ (by positivity) h 2)

theorem off_diag {C D : ℝ} {f : Density (n+1)} {b X : Fin (n+1) → Fin (n+1) → ℝ}
    (hf : IsLaw f) (hC : 0 < C)
    (hn : ∀ i, 0 ≤ zi B f i) (hz : z B f ≤ 1) (hm : meanNorm f ^ 2 ≤ z B f)
    (ht : (∑ i, |Affinity.average f h i - mean f i|) ≤ D * z B f)
    (he : rows (entry f h) ≤ C * z B f) (hr : rows b ≤ C * z B f)
    (hp : ∀ i j, i ≠ j → 0 ≤ X i j ∧ X i j ≤ C * (zi B f i + b i j ^ 2) ∧
          1/C ≤ raw f mid i j ∧
          |raw f h i j * raw f mid i j - kh f h i j * kh f h j i| ≤
            C * Real.sqrt (X i j * X j i)) :
    rows (raw f h) ≤ (Real.sqrt (2*C^2*(C^4+4)) * (3 + 2*D^2 + 2*C) * z B f)^2 := by
  have hz0 := (sq_nonneg _).trans hm
  have hw (i) : 0 ≤ budget B f h b i := by
    have := hn i
    unfold budget
    positivity
  have hh : rows (raw f h) ≤ (2*C^2*(C^4+4)) * (∑ i, budget B f h b i)^2 := by
    apply rows_bound (by positivity) hw
    intro i j hij
    obtain ⟨hx,hl,hk',hd⟩ := hp i j hij
    obtain ⟨hy,hr',_⟩ := hp j i hij.symm
    have hi := budget_pair hf h b hn i j hij
    have hj := budget_pair hf h b hn j i hij.symm
    exact rectangle_cost hC (hw i) (hw j) hx hy
      (hl.trans (mul_le_mul_of_nonneg_left hi.1 hC.le))
      (hr'.trans (mul_le_mul_of_nonneg_left hj.1 hC.le)) hj.2 hi.2 hk' hd
  have ha : (∑ i, Affinity.average f h i^2) ≤ 2*(D^2+1) * z B f := by
    rw [meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hm
    have h4 (i) : Affinity.average f h i ^ 2 ≤ 2*(Affinity.average f h i - mean f i)^2 + 2*mean f i^2 := by
      linarith only [sq_nonneg (Affinity.average f h i - 2*mean f i)]
    refine le_trans (Finset.sum_le_sum fun i _ => h4 i) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left (show (z B f)^2 ≤ z B f by nlinarith)
      (sq_nonneg D)
    linarith only [h5,sumsq_le (v := fun i => Affinity.average f h i - mean f i) ht,hm]
  have hs : ∑ i, budget B f h b i ≤ (3 + 2*D^2 + 2*C) * z B f := by
    rw [budget_sum]
    linarith only [ha,he,hr]
  rw [mul_assoc (Real.sqrt _) _ _, mul_pow, Real.sq_sqrt (by positivity)]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i) hs 2) (by positivity))

theorem estimate_of_rectangles (t : Test h H) (hs : Scalar κ) (hk : 0 < κ)
    (hb : 4 ≤ B) (hm : MarginalExpansion B) (hr : Rectangles B ρ h) :
    Estimate B ρ h := by
  obtain ⟨A,d,hA,hd,hex⟩ := hm
  obtain ⟨d',C,hd',hC,hrect⟩ := hr
  let D := (H+1)*7*A
  let E := H^2*8*A
  let F := Real.sqrt (2*C^2*(C^4+4)) * (3 + 2*D^2 + 2*C)
  have hH := t.pos
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  refine ⟨min (min d d') (min 1 ((1/16)^2/A)), D+E+F, by positivity, by positivity, ?_⟩
  intro m
  cases m with
  | zero =>
    intro f hf ho _ _
    have hz := z_nonneg hs hk hb hf ho
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    constructor <;> positivity
  | succ m =>
    intro f hf ho hp hz
    rw [le_min_iff,le_min_iff,le_min_iff] at hz
    have hz0 := z_nonneg hs hk hb hf ho
    obtain ⟨he,b,X,hb',hpair⟩ := hrect f hf ho hp hz.1.2
    have hi (i) := zi_bounds hs hk hb hf ho i
    have hlocal (i) : |Affinity.average f h i - mean f i| ≤ D * zi B f i ∧
        |raw f h i i - raw (cube (m+1)) h i i| ≤ E * zi B f i := by
      obtain ⟨e⟩ := hex f hf ho i ((hi i).2.trans hz.1.1)
      have hd0 := (le_div_iff₀' hA).mp ((hi i).2.trans hz.2.2)
      exact ⟨test_mean_entry hf ho t.toBoundedTest t.zero t.normalized i e hd0,
        t.diagonal hf ho i e hd0⟩
    have hmean : (∑ i, |Affinity.average f h i - mean f i|) ≤ D * z B f := by
      rw [z, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hlocal i).1
    have hg : (∑ i, |raw f h i i - raw (cube (m+1)) h i i|) ≤ E * z B f := by
      rw [z, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hlocal i).2
    have hc : rows (raw f h) ≤ (F * z B f)^2 :=
      off_diag hf hC (fun i => (hi i).1) hz.2.1 (mean_sq_le_z hs hk hb hf ho)
        hmean he hb' hpair
    refine ⟨hmean.trans (mul_le_mul_of_nonneg_right (by linarith) hz0), ?_⟩
    have hrow (i : Fin (m+1)) :
        (∑ j, (raw f h i j - raw (cube (m+1)) h i j)^2) =
        (raw f h i i - raw (cube (m+1)) h i i)^2 +
          ∑ j : Fin m, raw f h i (i.succAbove j)^2 := by
      rw [Fin.sum_univ_succAbove _ i]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [t.cube_cross _ _ (Fin.succAbove_ne i j).symm, sub_zero]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    have hh := sumsq_le (v := fun i => raw f h i i - raw (cube (m+1)) h i i) hg
    refine (add_le_add hh hc).trans ?_
    have haux : E^2 + F^2 ≤ (D+E+F)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right haux (sq_nonneg (z B f))]

end Diagonal.CompactTests

