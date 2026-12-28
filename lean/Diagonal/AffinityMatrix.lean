-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityRegression
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

/-! Recovering the compact test matrix, §5. The comparison with the pure
derivatives is pointwise in an ordered pair. The summations below use a
row for the pure estimates and a column for the mixed covariances. -/

def mid (x : ℝ) := if |x| ≤ 1/2 then (1:ℝ) else 0
def kh (f : Density n) (h : ℝ → ℝ) (i j : Fin n) :=
  ∫ x, mid (x i) * h (x j) * f x

def entry (f : Density n) (h : ℝ → ℝ) (i j : Fin n) :=
  kh f h i j - average f mid i * average f h j

theorem avg_mid {f : Density n} (hf : IsLaw f) (i : Fin n) :
    |average f mid i| ≤ 1 := by
  have h0 : ∀ x : V n, 0 ≤ mid (x i) * f x := by
    intro x
    unfold mid
    split <;> simp [hf.nonneg x]
  unfold average
  rw [abs_of_nonneg (integral_nonneg h0)]
  refine (integral_mono_of_nonneg (Eventually.of_forall h0) hf.integrable ?_).trans hf.mass.le
  filter_upwards with x
  unfold mid
  split <;> simp [hf.nonneg x]

theorem kh_bound {f : Density n} (hf : IsLaw f) (h : ℝ → ℝ) (i j : Fin n) :
    kh f h i j ^ 2 ≤ 2 * (entry f h i j ^ 2 + average f h j ^ 2) := by
  have hm := pow_le_pow_left₀ (abs_nonneg _) (avg_mid hf i) 2
  rw [sq_abs] at hm
  unfold entry
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (average f h j)),
    sq_nonneg (kh f h i j - 2 * average f mid i * average f h j)]

/-- A scalar version of the rectangle estimate after squaring, with
p and q the row and column budgets. -/
theorem rectangle_cost {C p q a k u v X Y : ℝ} (hC : 0 < C) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hl : X ≤ C*p) (hr : Y ≤ C*q)
    (hu : u^2 ≤ 2*q) (hv : v^2 ≤ 2*p)
    (hk : 1/C ≤ k) (hd : |a*k - u*v| ≤ C * Real.sqrt (X*Y)) :
    a^2 ≤ (2*C^2*(C^4+4))*(p*q) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hx hy)] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul hl hr hy (mul_nonneg hC.le hp)) (sq_nonneg C)
  have h3 := mul_le_mul hu hv (sq_nonneg _) (by positivity)
  have h4 : (a*k)^2 ≤ 2*(C^4+4)*(p*q) := by
    linarith only [h1,h2,h3,sq_nonneg (a*k - 2*u*v)]
  have h5 : 1 ≤ k*C := (div_le_iff₀ hC).mp hk
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h5 2) (sq_nonneg a)
  linarith only [h6, mul_le_mul_of_nonneg_left h4 (sq_nonneg C)]

def budget (B : ℝ) (f : Density (n+1)) (h : ℝ → ℝ)
    (b : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  zi B f i + average f h i ^ 2 + (∑ j, b i (i.succAbove j) ^ 2) +
    ∑ j, entry f h (i.succAbove j) i ^ 2

theorem budget_sum (B : ℝ) (f : Density (n+1)) (h : ℝ → ℝ)
    (b : Fin (n+1) → Fin (n+1) → ℝ) :
    ∑ i, budget B f h b i =
      z B f + (∑ i, average f h i ^ 2) + rows b + rows (entry f h) := by
  simp only [budget, Finset.sum_add_distrib, z, ← rows_transpose (entry f h)]
  rfl

theorem budget_pair {B : ℝ} {f : Density (n+1)} (hf : IsLaw f) (h : ℝ → ℝ)
    (b : Fin (n+1) → Fin (n+1) → ℝ) (hz : ∀ i, 0 ≤ zi B f i)
    (i j : Fin (n+1)) (hij : i ≠ j) :
    zi B f i + b i j ^ 2 ≤ budget B f h b i ∧ kh f h j i ^ 2 ≤ 2 * budget B f h b i := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have h1 := Finset.single_le_sum (s := Finset.univ)
    (f := fun t => b i (i.succAbove t) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 := Finset.single_le_sum (s := Finset.univ)
    (f := fun t => entry f h (i.succAbove t) i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  unfold budget
  constructor <;> linarith only [h1,h2,kh_bound hf h (i.succAbove k) i, hz i,
    sq_nonneg (average f h i),sq_nonneg (b i (i.succAbove k)),
    sq_nonneg (entry f h (i.succAbove k) i)]

theorem rows_bound {M : Fin (n+1) → Fin (n+1) → ℝ} {w : V (n+1)}
    {C : ℝ} (hc : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i j, i ≠ j → M i j ^ 2 ≤ C * (w i*w j)) :
    rows M ≤ C * (∑ i, w i)^2 := by
  rw [sq (∑ i, w i), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fin.sum_univ_succAbove w i, mul_add, mul_add]
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg hc (mul_nonneg (hw i) (hw i))))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h i (i.succAbove j) (Fin.succAbove_ne i j).symm


/-- Inputs in the interior square, the rectangle inequality, and the summed
bound for the covariances of k and h. The array b uses the convention
of (5.1), so it is its square that occurs in the estimates. -/
def RectangleInputs (B : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f (1/2) → z B f ≤ d →
      rows (entry f h) ≤ C * z B f ∧
      ∃ b X : Fin (m+1) → Fin (m+1) → ℝ, rows b ≤ C * z B f ∧
        ∀ i j, i ≠ j → 0 ≤ X i j ∧ X i j ≤ C * (zi B f i + b i j ^ 2) ∧
          1/C ≤ raw f mid i j ∧
          |raw f h i j * raw f mid i j - kh f h i j * kh f h j i| ≤
            C * Real.sqrt (X i j * X j i)

def TestMeans (B : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → z B f ≤ d →
      (∑ i, (average f h i - mean f i)^2) ≤ (C * z B f)^2

theorem recover_matrix {B κ : ℝ} {h : ℝ → ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : TestMeans B h) (hr : RectangleInputs B h) : TestEstimates B h := by
  obtain ⟨d₁,C₁,hd₁,hC₁,h₁⟩ := hm
  obtain ⟨d₂,C,hd₂,hC,h₂⟩ := hr
  let D := 2*C^2*(C^4+4)
  let E := 1 + 2*(C₁^2+1) + C + C
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨min 1 (min d₁ d₂), max C₁ (Real.sqrt D * E),by positivity,by positivity,?_⟩
  intro m f hf ho hp hz
  have h1 := h₁ f hf ho (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hentry,b,X,hb',hpair⟩ :=
    h₂ f hf ho hp (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hz1 : z B f ≤ 1 := hz.trans (min_le_left _ _)
  have hz0 := z_nonneg hs hk hb hf ho
  refine ⟨h1.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hz0) _),?_⟩
  have hn (i) := (zi_bounds hs hk hb hf ho i).1
  have hw (i) : 0 ≤ budget B f h b i := by
    have := hn i
    unfold budget
    positivity
  have hh : rows (raw f h) ≤ D * (∑ i, budget B f h b i)^2 := by
    apply rows_bound hD.le hw
    intro i j hij
    obtain ⟨hx,hl,hk',hd⟩ := hpair i j hij
    obtain ⟨hy,hr',_⟩ := hpair j i hij.symm
    have hi := budget_pair hf h b hn i j hij
    have hj := budget_pair hf h b hn j i hij.symm
    exact rectangle_cost hC (hw i) (hw j) hx hy
      (hl.trans (mul_le_mul_of_nonneg_left hi.1 hC.le))
      (hr'.trans (mul_le_mul_of_nonneg_left hj.1 hC.le)) hj.2 hi.2 hk' hd
  have hm' : (∑ i, average f h i^2) ≤ 2*(C₁^2+1) * z B f := by
    have h3 := mean_sq_le_z hs hk hb hf ho
    rw [meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
    have h4 (i) : average f h i ^ 2 ≤ 2*(average f h i - mean f i)^2 + 2*mean f i^2 := by
      linarith only [sq_nonneg (average f h i - 2*mean f i)]
    refine le_trans (Finset.sum_le_sum fun i _ => h4 i) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left (show (z B f)^2 ≤ z B f by nlinarith)
      (sq_nonneg C₁)
    linarith only [h5,h1,h3]
  have hsum : ∑ i, budget B f h b i ≤ E * z B f := by
    rw [budget_sum]
    unfold E
    linarith only [hm',hentry,hb']
  refine hh.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right C₁ (Real.sqrt D * E)) hz0) _))
  rw [mul_assoc (Real.sqrt D) E _, mul_pow, Real.sq_sqrt hD.le]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i) hsum 2) hD.le


theorem Expansion.linearize {p : ℝ → ℝ} {A d : ℝ} (E : Expansion p A d)
    (hd : A*d ≤ (1/16)^2) {x : ℝ} (hx : |x| < 1) :
    |2*p x - (1+E.h+E.slope*x)| ≤ 4*A*d + 3*E.u x := by
  have ha : |E.h|^2 ≤ A*d := by nlinarith [E.height, abs_nonneg E.h]
  have hb : |E.slope*x|^2 ≤ A*d := by
    rw [sq_abs, mul_pow]
    have hs : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx.le
    exact (mul_le_of_le_one_right (sq_nonneg _) hs).trans E.tilt
  let r := E.h + E.slope*x
  have hc : r^2 ≤ 4*(A*d) := by
    rw [sq_abs] at ha hb
    unfold r
    linarith only [ha,hb,sq_nonneg (E.h - E.slope*x)]
  have hr : |r| ≤ 1 := by nlinarith [sq_abs r]
  have he : Real.exp r ≤ 3 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_le hr)).2]
  rw [E.formula _ hx, show Real.exp (E.h + E.slope*x) * (1-E.u x) - (1+E.h+E.slope*x) =
    (Real.exp r - 1 - r) - Real.exp r * E.u x by unfold r; ring]
  refine (abs_sub _ _).trans ?_
  have hu := (E.bounds x hx).1
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hu]
  linarith only [Real.abs_exp_sub_one_sub_id_le hr,hc,mul_le_mul_of_nonneg_right he hu]

theorem eval_coordinate {f : Density (n+1)} (hf : IsLaw f) (ho : OnCube f)
    {h : ℝ → ℝ} {H : ℝ} (hh : BoundedTest h H) (i : Fin (n+1)) :
    Eval (fun t => h t * marginal f i t) (average f h i) := by
  let F := fun x : V (n+1) => h (x i) * f x
  have hi : Integrable F := test_int hf ho hh i
  have he : (fun t => ∫ y, sectionAt F i t y) = fun t => h t * marginal f i t := by
    ext t
    simp [F, marginal, sectionAt, integral_const_mul]
  rw [← he]
  exact ⟨((split_integrable_iff F i).mpr hi).integral_prod_left,(integrate_split hi i).symm⟩

theorem line_x : Eval (fun t => t * line t) 0 ∧ Eval (fun t => t*t * line t) (1/3) := by
  have he : line = (Icc (-1:ℝ) 1).indicator (fun _ => (1/2:ℝ)) := by
    ext x
    simp [line,indicator,abs_le]
  have h1 : Integrable (fun t => t * line t) := by
    refine line_integrable.mono' (aestronglyMeasurable_id.mul line_integrable.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : |x| ≤ 1
    · simp only [line,ite_eq_left hx,Real.norm_eq_abs,abs_mul]
      norm_num
      linarith
    simp [line,hx]
  have h2 : (∫ t, t*t*line t) = 1/3 := by
    rw [he, Diagonal.Box.integral_sq_mul_indicator_Icc_const]
    norm_num
  exact ⟨⟨h1, by rw [he, Diagonal.Box.integral_mul_indicator_Icc_const]⟩,
    ⟨Integrable.of_integral_ne_zero (by rw [h2]; norm_num),h2⟩⟩

theorem eval_minus {F G : ℝ → ℝ} {u v : ℝ} (hf : Eval F u) (hg : Eval G v) :
    Eval (fun x => F x - G x) (u-v) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩


theorem test_mean_entry {f : Density (n+1)} {h : ℝ → ℝ} {H A d : ℝ}
    (hf : IsLaw f) (ho : OnCube f) (hh : BoundedTest h H)
    (h0 : Eval (fun t => h t * line t) 0) (h1 : Eval (fun t => h t * t * line t) (1/3))
    (i : Fin (n+1)) (E : Expansion (marginal f i) A d) (hd : A*d ≤ (1/16)^2) :
    |average f h i - mean f i| ≤ (H+1)*7*A*d := by
  have hx := line_x
  have hp := eval_minus (eval_coordinate hf ho hh i) (eval_coordinate hf ho id_test i)
  have he := eval_minus hp (((eval_minus h0 hx.1).mul (1+E.h)).add
    ((eval_minus h1 hx.2).mul E.slope))
  simp only [sub_self, mul_zero, add_zero, sub_zero] at he
  have ht : Eval line 1 := ⟨line_integrable,line_mass⟩
  have hu : Eval (fun x => line x * E.u x) (∫ x, line x * E.u x) := ⟨E.integrable,rfl⟩
  have hr := ((ht.mul (4*A*d)).add (hu.mul 3)).mul (H+1)
  change |average f h i - average f id i| ≤ _
  rw [← he.2, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _)
    (le_trans (integral_mono_ae he.1.norm hr.1 ?_) ?_)
  · filter_upwards [volume.ae_ne (1:ℝ), volume.ae_ne (-1:ℝ)] with x hx1 hx2
    dsimp only [id_eq]
    by_cases hx' : |x| ≤ 1
    · have hx0 : |x| < 1 := by
        rw [abs_le] at hx'
        exact abs_lt.mpr ⟨lt_of_le_of_ne hx'.1 hx2.symm,lt_of_le_of_ne hx'.2 hx1⟩
      have ht1 : |h x - x| ≤ H+1 :=
        (abs_sub _ _).trans (add_le_add (hh.bdd _ hx') hx')
      have hlin := E.linearize hd hx0
      simp only [line, ite_eq_left hx', Real.norm_eq_abs]
      have hf' := mul_le_mul ht1 hlin (abs_nonneg _) (by linarith [hh.pos])
      rw [← abs_mul, abs_le] at hf'
      rw [abs_le]
      constructor <;> linarith only [hf'.1,hf'.2]
    have hz := marginal_line ho i x
    simp [line,hx'] at hz
    simp [line,hx',← hz]
  rw [hr.2]
  linarith only [mul_le_mul_of_nonneg_left E.residual (show 0 ≤ H+1 by linarith [hh.pos])]

theorem test_means {B κ H : ℝ} {h : ℝ → ℝ} (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hh : BoundedTest h H)
    (h0 : Eval (fun t => h t * line t) 0) (h1 : Eval (fun t => h t * t * line t) (1/3)) :
    TestMeans B h := by
  obtain ⟨A,d,hA,hd,hex⟩ := hm
  have hH := hh.pos
  let K := (H+1)*7*A
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min d ((1/16)^2 / A),K,by positivity,hK,?_⟩
  intro m f hf ho hz
  have hi (i) := zi_bounds hs hk hb hf ho i
  have he (i) : (average f h i - mean f i)^2 ≤ K * z B f * (K * zi B f i) := by
    obtain ⟨E⟩ := hex f hf ho i ((hi i).2.trans (hz.trans (min_le_left _ _)))
    have ht := test_mean_entry hf ho hh h0 h1 i E
      ((le_div_iff₀' hA).mp ((hi i).2.trans (hz.trans (min_le_right _ _))))
    rw [← sq_abs, sq]
    exact mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left (hi i).2 hK.le)) ht
      (abs_nonneg _) (mul_nonneg hK.le (z_nonneg hs hk hb hf ho))
  refine le_trans (Finset.sum_le_sum fun i _ => he i) ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sq]
  exact le_rfl

end Affinity
end Diagonal

