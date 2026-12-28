-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel

namespace Direct

/-! A rigidity argument for the two cumulative profiles, using both halves
of the Prékopa inequality. -/

def Mid (A B C : ℝ → ℝ) (m : ℝ) : Prop :=
  ∀ x y, Real.sqrt (A x * B y) ≤ C ((x+y)/2) ∧
    Real.sqrt ((m-A x)*(m-B y)) ≤ m - C ((x+y)/2)

lemma loss {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : c ≤ u) :
    c * (u+v-2*Real.sqrt (u*v)) ≤ (u-v)^2 := by
  have ht : 0 ≤ Real.sqrt (u*v) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (mul_nonneg hu hv)
  have h₁ : 0 ≤ u+v-2*Real.sqrt (u*v) := by
    rw [Real.sqrt_mul hu]
    linarith [sq_nonneg (Real.sqrt u-Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h₂ : c ≤ u+v+2*Real.sqrt (u*v) := by linarith
  linarith only [mul_le_mul_of_nonneg_right h₂ h₁,hs]

structure Cumul (A : ℝ → ℝ) (m : ℝ) : Prop where
  pos : ∀ t, 0 < A t
  le : ∀ t, A t ≤ m
  mono : Monotone A
  lip : ∀ x y, |A x-A y| ≤ |x-y|
  low : Tendsto A atBot (𝓝 0)
  high : Tendsto A atTop (𝓝 m)

variable {A B C : ℝ → ℝ} {m : ℝ}

/-- Compare the two pairings at the same midpoint. The lower and upper
cumulative inequalities control opposite sides of each arithmetic mean,
and their errors are quadratic in the differences of the endpoint values. -/
lemma compare_step (hA : Cumul A m) (hB : Cumul B m) (hC : Mid A B C m)
    {u v d c ε : ℝ} (hc : 0 < c)
    (h₁ : c ≤ A u) (h₂ : c ≤ A v) (h₃ : c ≤ m-A u) (h₄ : c ≤ m-A v)
    (hu : |A u-B (u+d)| ≤ ε) (h : |u-v| ≤ ε) :
    |A v - B (v+d)| ≤ |A u - B (u+d)| + 8 * ε^2/c := by
  have hxy : |A v - B (u+d)| ≤ 2*ε := by
    linarith only [abs_sub_le (A v) (A u) (B (u+d)),hu,hA.lip v u,
      show |v-u| ≤ ε by rwa [abs_sub_comm]]
  have hyx : |A u - B (v+d)| ≤ 2*ε := by
    have hl := hB.lip (u+d) (v+d)
    rw [add_sub_add_right_eq_sub] at hl
    linarith only [abs_sub_le (A u) (B (u+d)) (B (v+d)),hu,hl,h]
  have aux (x y : ℝ) (hx : c ≤ A x) (hx' : c ≤ m-A x)
      (hb : |A x - B (y+d)| ≤ 2*ε) :
      c*(A x+B (y+d)-2*C ((x+(y+d))/2)) ≤ (2*ε)^2 ∧
      c*(2*C ((x+(y+d))/2)-A x-B (y+d)) ≤ (2*ε)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hh
    have h0 := hC x (y+d)
    constructor
    · linarith only [hh,loss (hA.pos x).le (hB.pos (y+d)).le hx,
        mul_le_mul_of_nonneg_left h0.1 hc.le]
    linarith only [hh,loss (sub_nonneg.mpr (hA.le x))
      (sub_nonneg.mpr (hB.le (y+d))) hx',mul_le_mul_of_nonneg_left h0.2 hc.le]
  have a := aux v u h₂ h₄ hxy
  have b := aux u v h₁ h₃ hyx
  rw [show (u+(v+d))/2=(v+(u+d))/2 by ring] at b
  rw [abs_le]
  constructor
  · have : B (v+d) - A v - |A u - B (u+d)| ≤ 8 * ε^2/c := by
      rw [le_div_iff₀ hc]
      linarith only [a.2,b.1,mul_le_mul_of_nonneg_right (neg_le_abs (A u-B (u+d))) hc.le]
    linarith
  have : A v - B (v+d) - |A u - B (u+d)| ≤ 8 * ε^2/c := by
    rw [le_div_iff₀ hc]
    linarith only [a.1,b.2,mul_le_mul_of_nonneg_right (le_abs_self (A u-B (u+d))) hc.le]
  linarith

private lemma margin (hA : Cumul A m) {u t : ℝ} (hu : A u < m) (ht : A t < m) :
    let c := min (A (min u t)) (m-A (max u t))
    0 < c ∧ ∀ v ∈ uIcc u t, c ≤ A v ∧ c ≤ m-A v := by
  let c := min (A (min u t)) (m-A (max u t))
  have hc : 0 < c := by
    apply lt_min (hA.pos _)
    apply sub_pos.mpr
    rcases le_total u t with h|h
    · simpa [max_eq_right h] using ht
    simpa [max_eq_left h] using hu
  have hb (v : ℝ) (hv : v ∈ uIcc u t) : c ≤ A v ∧ c ≤ m-A v :=
    ⟨(min_le_left _ _).trans (hA.mono hv.1),
      (min_le_right _ _).trans (sub_le_sub_left (hA.mono hv.2) _)⟩
  exact ⟨hc,hb⟩

private lemma mesh {n : ℕ} (np : 0 < (n:ℝ)) (u t : ℝ) (k : ℕ) (hk : k ≤ n) :
    u + (k:ℝ) / n * (t-u) ∈ uIcc u t := by
  have h : (k:ℝ) / n ≤ 1 := (div_le_one np).mpr (by exact_mod_cast hk)
  have h' : 0 ≤ (k:ℝ) / n := by positivity
  rcases le_total u t with ha|ha
  · rw [uIcc_of_le ha]
    constructor <;> nlinarith
  rw [uIcc_of_ge ha]
  constructor <;> nlinarith

/-- On a short interval the accumulated error over n mesh steps is
bounded by one mesh width. Refinement therefore gives exact equality. -/
lemma equal_below (hA : Cumul A m) (hB : Cumul B m) (hC : Mid A B C m)
    {u t d : ℝ} (he : A u = B (u+d)) (hu : A u < m) (ht : A t < m)
    (hshort : 8*|t-u| ≤ min (A (min u t)) (m-A (max u t))) :
    A t = B (t+d) := by
  let c := min (A (min u t)) (m-A (max u t))
  obtain ⟨hc,hb⟩ := margin hA hu ht
  by_contra hn
  let D := |A t - B (t+d)|
  have hd : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hn)
  let R := |t-u|
  have hr : 0 < R := abs_pos.mpr (sub_ne_zero.mpr (by rintro rfl; exact hn he))
  obtain ⟨n,hn'⟩ := exists_nat_gt (8*R^2/c / D)
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn'
  let ε := R/(n:ℝ)
  have hp : 0 < ε := div_pos hr np
  have hsmall : n * (8*ε^2/c) < D := by
    rw [show n * (8*ε^2/c) = 8*R^2/c / n by unfold ε; field_simp]
    exact (div_lt_iff₀ np).mpr (by
      have hh := (div_lt_iff₀ hd).mp hn'
      linarith only [hh])

  let x (k : ℕ) := u + (k:ℝ) / n * (t-u)
  have ix (k) (hk : k ≤ n) : x k ∈ uIcc u t := mesh np u t k hk
  have hR : 8*R ≤ c := by exact hshort
  have key : ∀ k : ℕ, k ≤ n → |A (x k) - B (x k+d)| ≤ k * (8*ε^2/c) := by
    intro k
    induction k with
    | zero => simp [x,he]
    | succ k ih =>
      intro hk
      have hk' := Nat.le_of_succ_le hk
      have hi := ih hk'
      have hk₁ := hb _ (ix k hk')
      have hk₂ := hb _ (ix (k+1) hk)
      have hx : |x k - x (k+1)| ≤ ε := by
        rw [show x k - x (k+1) = -(t-u)/(n:ℝ) by unfold x; push_cast; ring,
          abs_div,abs_neg,abs_of_pos np]

      have hi' : |A (x k) - B (x k+d)| ≤ ε := by
        apply hi.trans
        apply (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast hk')
          (by positivity : 0 ≤ 8*ε^2/c)).trans
        rw [show (n:ℝ) * (8*ε^2/c) = (8*R/c)*ε by unfold ε; field_simp]
        exact mul_le_of_le_one_left hp.le (by rw [div_le_iff₀ hc,one_mul]; exact hR)
      have he' := compare_step hA hB hC hc hk₁.1 hk₂.1 hk₁.2 hk₂.2 hi' hx
      push_cast
      linarith only [hi,he']
  have hfinal := key n le_rfl
  rw [show x n = t by unfold x; rw [div_self np.ne']; ring] at hfinal
  exact (not_lt_of_ge hfinal) hsmall

lemma align (hA : Cumul A m) (hB : Cumul B m) (hC : Mid A B C m)
    {u t d : ℝ} (he : A u = B (u+d)) (hu : A u < m) (ht : A t < m) :
    A t = B (t+d) := by
  let c := min (A (min u t)) (m-A (max u t))
  obtain ⟨hc,hb⟩ := margin hA hu ht
  obtain ⟨n,hn⟩ := exists_nat_gt (8 * |t-u| / c)
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let x (k : ℕ) := u + (k:ℝ) / n * (t-u)
  have ix (k) (hk : k ≤ n) : x k ∈ uIcc u t := mesh np u t k hk
  have key : ∀ k : ℕ, k ≤ n → A (x k) = B (x k+d) := by
    intro k
    induction k with
    | zero => simp [x,he]
    | succ k ih =>
      intro hk
      have hk' := Nat.le_of_succ_le hk
      have hk₁ := hb _ (ix k hk')
      have hk₂ := hb _ (ix (k+1) hk)
      apply equal_below hA hB hC (ih hk') (by linarith) (by linarith)
      have hh : 8*|x (k+1) - x k| ≤ c := by
        rw [show x (k+1) - x k = (t-u)/(n:ℝ) by unfold x; push_cast; ring,
          abs_div,abs_of_pos np,← mul_div_assoc,div_le_iff₀ np]
        linarith only [(div_lt_iff₀ hc).mp hn]
      apply hh.trans
      rcases le_total (x k) (x (k+1)) with hx|hx
      · rw [min_eq_left hx,max_eq_right hx]; exact le_min hk₁.1 hk₂.2
      rw [min_eq_right hx,max_eq_left hx]; exact le_min hk₂.1 hk₁.2
  have hfinal := key n le_rfl
  rwa [show x n = t by unfold x; rw [div_self np.ne']; ring] at hfinal

lemma Cumul.cont (h : Cumul A m) : Continuous A :=
  (LipschitzWith.of_dist_le_mul (K := 1) (by
    intro x y; simpa [Real.dist_eq] using h.lip x y)).continuous

lemma Cumul.point (h : Cumul A m) (hm : 0 < m) : ∃ x, A x = m/2 := by
  obtain ⟨x,hx⟩ := (h.low.eventually (gt_mem_nhds (half_pos hm))).exists
  obtain ⟨y,hy⟩ := (h.high.eventually (lt_mem_nhds (half_lt_self hm))).exists
  have hxy := h.mono.reflect_lt (hx.trans hy)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hxy.le h.cont.continuousOn
    (show m/2 ∈ Icc (A x) (A y) from ⟨hx.le,hy.le⟩)
  exact ⟨z,hz⟩

/-- Match the half-mass levels, propagate the match while A is below
the total mass, and reverse the roles to handle saturation. -/
lemma translate (hA : Cumul A m) (hB : Cumul B m) (hC : Mid A B C m) (hm : 0 < m) :
    ∃ d : ℝ, ∀ t, A t = B (t+d) := by
  obtain ⟨x,hx⟩ := hA.point hm
  obtain ⟨y,hy⟩ := hB.point hm
  let d := y-x
  have he : A x = B (x+d) := by rw [show x+d = y by unfold d; ring,hx,hy]
  refine ⟨d,fun t => ?_⟩
  by_cases ht : A t < m
  · exact align hA hB hC he (by rw [hx]; linarith) ht
  by_cases hb : B (t+d) < m
  · have hc : Mid B A C m := by
      intro a b
      simpa only [mul_comm,add_comm] using hC b a
    have hh := align hB hA hc (u := y) (d := -d)
      (by rw [show y + -d = x by unfold d; ring,hy,hx]) (by rw [hy]; linarith) hb
    rw [add_neg_cancel_right] at hh
    exact hh.symm
  exact le_antisymm ((hA.le _).trans (not_lt.mp hb)) ((hB.le _).trans (not_lt.mp ht))

end Direct
end Diagonal.Parallel
