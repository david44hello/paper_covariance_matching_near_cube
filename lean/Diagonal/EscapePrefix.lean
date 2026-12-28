-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.EscapeCov
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Escape
variable {n : ℕ} {f : Density n}

/-! Removing the operator norm restriction by induction on leading marginals. -/

theorem proj_avg (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (v : V n) :
    (∫ x, proj v x ^ 2 * f x) = ∑ i, ∑ j, v i * v j * cov f i j := by
  let A : Mat n := Matrix.of fun i j => v i * v j
  have h (x : V n) : proj v x ^ 2 = form A x := by
    unfold proj form
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, Matrix.of_apply]
    ring
  simp_rw [h]
  exact form_avg hf hc hv A

theorem proj_err (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (v : V n) :
    3 * (∫ x, proj v x ^ 2 * f x) - len2 v = ∑ i, ∑ j, v i * v j * err f i j := by
  rw [proj_avg hf hc hv, len2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [err, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, pow_two]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem op_half (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (h : covError f ^ 2 ≤ 1 / 4) : Op f (1 / 2) := by
  intro v
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n => v p.1 * v p.2) (fun p => err f p.1 p.2)
  simp only [Fintype.sum_prod_type, mul_pow] at hs
  have he : (∑ i, ∑ j, v i ^ 2 * v j ^ 2) = len2 v ^ 2 := by
    simp only [len2, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [he, ← proj_err hf hc hv] at hs
  rw [cov_sq] at h
  have h1 := hs.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hn := len2_nn v
  have he' : 3 * (∫ x, proj v x ^ 2 * f x) - len2 v ≤ len2 v / 2 :=
    le_of_sq_le_sq (by linarith only [h1]) (by positivity)
  linarith only [he']

theorem cube_op (n : ℕ) : Op (cube n) 1 := by
  have h : covError (cube n) ^ 2 ≤ 1 / 4 := by
    have he : err (cube n) = 0 := by
      ext i j
      by_cases h : i = j <;> simp [err, cube_cov, h]
    rw [cov_sq, he]
    simp [frob2]
  intro v
  exact (op_half (cube_isLaw n) (cube_centered n) (cube_var n) h v).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (len2_nn v))

def initial (x : V (n+1)) : V n := fun i => x i.castSucc

/-- The one-coordinate Prékopa marginal, with its change-of-variables formula.
No pair, moment or escape assumptions occur in this input. -/
def Marginal (f : Density (n+1)) (g : Density n) : Prop :=
  ∀ φ : Density n, Measurable φ →
    (∫ x, φ (initial x) * f x) = ∫ y, φ y * g y

def Prekopa : Prop := ∀ {n : ℕ} {f : Density (n+1)}, IsLaw f →
    ∃ g : Density n, IsLaw g ∧ Marginal f g

theorem marginal_props {f : Density (n+1)} {g : Density n} {ρ : ℝ}
    (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (hp : Pair f ρ)
    (hm : Marginal f g) :
    Centered g ∧ UnitVar g ∧ Pair g ρ ∧ escape g ≤ escape f := by
  have hcg : Centered g := by
    funext i
    have he : mean f i.castSucc = mean g i := hm (fun y => y i) (measurable_pi_apply i)
    rw [show mean f = 0 from hc] at he
    exact he.symm
  have he (i j : Fin n) : cov f i.castSucc j.castSucc = cov g i j := by
    simp only [cov, Matrix.of_apply, show mean f = 0 from hc, show mean g = 0 from hcg, sub_zero]
    exact hm (fun y => y i * y j) (by fun_prop)
  refine ⟨hcg, fun i => (he i i).symm.trans (hv _), ?_, ?_⟩
  · intro i j hij
    rw [← he, ← he, ← he]
    exact hp _ _ (fun h => hij (Fin.castSucc_injective _ h))
  let s : Set (V (n+1)) := initial ⁻¹' (Q n)ᶜ
  have hs : MeasurableSet s := (closedQ n).measurableSet.compl.preimage
    (show Measurable (@initial n) by unfold initial; fun_prop)
  have hsub : s ⊆ (Q (n + 1))ᶜ := fun x hx h => hx (fun i => h i.castSucc)
  have h := hm ((Q n)ᶜ.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator (closedQ n).measurableSet.compl)
  have h1 (x : V (n+1)) : (Q n)ᶜ.indicator (fun _ => (1 : ℝ)) (initial x) * f x =
      s.indicator f x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (show initial x ∈ (Q n)ᶜ from hx), one_mul]
    rw [indicator_of_notMem hx, indicator_of_notMem (show initial x ∉ (Q n)ᶜ from hx), zero_mul]
  have h2 (x : V n) : (Q n)ᶜ.indicator (fun _ => (1 : ℝ)) x * g x =
      (Q n)ᶜ.indicator g x := by by_cases hx : x ∈ Q n <;> simp [hx]
  simp_rw [h1, h2, integral_indicator hs, integral_indicator (closedQ n).measurableSet.compl] at h
  exact h.ge.trans (setIntegral_mono_set hf.integrable.integrableOn
    (Eventually.of_forall hf.nonneg) (Eventually.of_forall hsub))

theorem op_step {f : Density (n+1)} {g : Density n}
    (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f)
    (hm : Marginal f g) (hop : Op g (1/2)) : Op f 1 := by
  intro v
  let u := initial v
  let j := Fin.last n
  let w := Fin.snoc u (0 : ℝ) (α := fun _ => ℝ)
  have hw (x : V (n+1)) : proj w x = proj u (initial x) := by
    rw [proj, Fin.sum_univ_castSucc]
    simp [w, proj, initial]
  have hp (x : V (n+1)) : proj v x = proj w x + v j * x j := by
    rw [hw, proj, Fin.sum_univ_castSucc]
    rfl
  have he : len2 v = len2 u + v j ^ 2 := Fin.sum_univ_castSucc _
  have h := hm (fun y => proj u y ^ 2) (by unfold proj; fun_prop)
  simp_rw [← hw] at h
  have h1 := h.le.trans (hop u)
  have h2 : (∫ x, proj v x ^ 2 * f x) ≤
      ∫ x, 2 * (proj w x ^ 2 * f x) + (2 * v j ^ 2) * (x j ^ 2 * f x) := by
    apply integral_mono (int_proj_sq hf hc hv v)
      (((int_proj_sq hf hc hv w).const_mul 2).add ((int_sq hc hv j).const_mul _))
    intro x
    simp only [Pi.add_apply, hp]
    linarith only [mul_nonneg (sq_nonneg (proj w x - v j * x j)) (hf.nonneg x)]
  rw [integral_add ((int_proj_sq hf hc hv w).const_mul _) ((int_sq hc hv j).const_mul _),
    integral_const_mul, integral_const_mul, full_sq hc hv j] at h2
  rw [he]
  linarith only [h1, h2, sq_nonneg (v j)]

/-- The first leading marginal that could violate the conclusion already has
operator norm at most one. The inductive formulation includes dimension zero. -/
theorem remove_op (hpr : Prekopa) {ρ δ : ℝ}
    (hlocal : ∀ {m : ℕ} {g : Density m}, IsLaw g → Centered g → UnitVar g → Pair g ρ →
      escape g ≤ δ → Op g 1 → covError g ^ 2 ≤ 1 / 4)
    (hf : IsLaw f) (hc : Centered f) (hv : UnitVar f) (hp : Pair f ρ)
    (he : escape f ≤ δ) : Op f 1 := by
  induction n with
  | zero =>
    intro v
    simp [proj, len2]
  | succ n ih =>
    obtain ⟨g, hg, hm⟩ := hpr hf
    obtain ⟨hc', hv', hp', he'⟩ := marginal_props hf hc hv hp hm
    have hop := ih hg hc' hv' hp' (he'.trans he)
    exact op_step hf hc hv hm (op_half hg hc' hv'
      (hlocal hg hc' hv' hp' (he'.trans he) hop))

end Escape
end Diagonal
