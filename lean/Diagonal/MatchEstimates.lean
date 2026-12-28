-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

/-- The loss factor at zero is interpreted using the continuous extension of x log x. -/
def loss (n : ℕ) (x : ℝ) : ℝ := min (x * n) (x - x * Real.log x)

theorem continuous_loss (n : ℕ) : Continuous (loss n) :=
  (continuous_id.mul continuous_const).min (continuous_id.sub Real.continuous_mul_log)

theorem loss_eq {x : ℝ} (n : ℕ) (hx : 0 ≤ x) :
    loss n x = x * min (n : ℝ) (1 - Real.log x) := by
  rw [mul_min_of_nonneg _ _ hx, mul_sub, mul_one]
  rfl

theorem loss_ge {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ loss n x := by
  have h : 1 ≤ min (n : ℝ) (1 - Real.log x) := le_min
    (by exact_mod_cast hn) (by linarith [Real.log_nonpos hx hx'])
  rw [loss_eq n hx]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h hx

theorem tangent_bound {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) :
    Real.sqrt n * loss n x ≤ (Real.sqrt n)⁻¹ + x * (Real.sqrt n * Real.log n) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hs := Real.sqrt_pos_of_pos h
  have hh : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_iff h.ne', ← div_eq_inv_mul, eq_div_iff hs.ne', Real.mul_self_sqrt h.le]
  rw [← hh, mul_left_comm x, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rcases hx.eq_or_lt with h0|h0
  · simp [← h0, loss, h.le]
  rw [loss_eq n hx]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hx).trans ?_
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos h h0))
  rw [Real.log_inv, Real.log_mul h.ne' h0.ne'] at hb
  have hi : x * ((n : ℝ) * x)⁻¹ = (n : ℝ)⁻¹ := by field_simp
  linarith [mul_le_mul_of_nonneg_left hb hx]

open Asymptotics in
theorem small_scale {u : ℕ → ℝ}
    (hu : u =o[atTop] (fun k : ℕ => 1 / (Real.sqrt k * Real.log k)))
    (hu' : ∀ᶠ k in atTop, 0 ≤ u k ∧ u k ≤ 1) :
    Tendsto (fun k : ℕ => Real.sqrt k * loss k (u k)) atTop (𝓝 0) := by
  have hc : ∀ᶠ k : ℕ in atTop, 1 / (Real.sqrt k * Real.log k) = 0 → u k = 0 := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    have hl := Real.log_pos hk'
    have hp : 0 < 1 / (Real.sqrt k * Real.log k) := by positivity
    exact fun h => (hp.ne' h).elim
  have hl : Tendsto (fun k : ℕ => u k * (Real.sqrt k * Real.log k)) atTop (𝓝 0) := by
    simpa only [one_div, div_inv_eq_mul] using (Asymptotics.isLittleO_iff_tendsto' hc).mp hu
  have hs : Tendsto (fun k : ℕ => (Real.sqrt k)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have he := hs.add hl
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hu'] with k hk hk'
    exact mul_nonneg (Real.sqrt_nonneg _) (hk'.1.trans (loss_ge hk hk'.1 hk'.2))
  · filter_upwards [eventually_ge_atTop 1, hu'] with k hk hk'
    exact tangent_bound hk hk'.1

/-- Squeeze the vertical log contribution without a uniform Taylor remainder. -/
theorem vertical_log {u v a : ℕ → ℝ} {U V : ℝ}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (ha : ∀ᶠ k : ℕ in atTop, a k = 1 - (2 * u k - v k / k) / k) :
    Tendsto (fun k : ℕ => -(k : ℝ) * Real.log (a k)) atTop (𝓝 (2 * U)) := by
  have ht : Tendsto (fun k : ℕ => 2 * u k - v k / k) atTop (𝓝 (2 * U)) := by
    simpa only [sub_zero] using (hu.const_mul 2).sub (hv.div_atTop tendsto_natCast_atTop_atTop)
  have ht' : Tendsto a atTop (𝓝 1) := by
    apply Tendsto.congr' (EventuallyEq.symm ha)
    simpa only [sub_zero] using
      tendsto_const_nhds (x := (1 : ℝ)) |>.sub (ht.div_atTop tendsto_natCast_atTop_atTop)
  have hpos := ht'.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hb : ∀ᶠ k : ℕ in atTop, k * (1 - a k) = 2 * u k - v k / k := by
    filter_upwards [ha, eventually_gt_atTop 0] with k he hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    rw [he]
    field_simp
    ring
  have hc := ht.congr' (EventuallyEq.symm hb)
  have hd := hc.div ht' one_ne_zero
  rw [div_one] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hd ?_ ?_
  · filter_upwards [hpos] with k hk
    have h := Real.log_le_sub_one_of_pos hk
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  · filter_upwards [hpos] with k hk
    have h := Real.one_sub_inv_le_log_of_pos hk
    simp only [Pi.div_apply]
    rw [show (k : ℝ) * (1 - a k) / a k = -(k : ℝ) * (1 - (a k)⁻¹) by
      field_simp; ring]
    exact mul_le_mul_of_nonpos_left h (by simp)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def frob (A : Mat n) : ℝ := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

theorem frob_sq (A : Mat n) : frob A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem logdet_le {A : Mat n} (ha : A.PosDef) :
    Real.log A.det ≤ A.trace - n := by
  rw [ha.isHermitian.det_eq_prod_eigenvalues, ha.isHermitian.trace_eq_sum_eigenvalues]
  have hp : ∀ i, 0 < ha.isHermitian.eigenvalues i := ha.eigenvalues_pos
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hp i).ne')]
  simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (hp i))

/-- The squared Frobenius norm across a directed cut. -/
def block (A : Mat n) (s : Fin n → Bool) : ℝ :=
  ∑ i, ∑ j, if s i = false ∧ s j = true then A i j ^ 2 else 0

private def flipBit (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by ext j; by_cases h : j = i <;> simp [h]
  right_inv s := by ext j; by_cases h : j = i <;> simp [h]

private theorem four_cuts (i j : Fin n) (x : ℝ) :
    4 * (∑ s : Fin n → Bool, if s i = false ∧ s j = true then x else 0) =
    ∑ _s : Fin n → Bool, if i = j then 0 else x := by
  let f := fun s : Fin n → Bool => if s i = false ∧ s j = true then x else 0
  have he (s : Fin n → Bool) :
      f s + f (flipBit i s) + f (flipBit j s) + f (flipBit j (flipBit i s)) =
      if i = j then 0 else x := by
    by_cases hij : i = j
    · subst j
      cases hi : s i <;> simp [f, flipBit]
    cases hi : s i <;> cases hj : s j <;> simp [f, flipBit, hi, hj, hij, Ne.symm hij]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => he s)
  simp only [Finset.sum_add_distrib, Equiv.sum_comp (flipBit i) (fun s => f (flipBit j s)),
    Equiv.sum_comp (flipBit i) f, Equiv.sum_comp (flipBit j) f] at hh
  change 4 * (∑ s, f s) = _
  linarith

/-- Average over all fair random partitions, including the empty blocks. -/
theorem partition_sum (A : Mat n) :
    (∑ _s : Fin n → Bool, frob A ^ 2) =
    ∑ s : Fin n → Bool, ((∑ i, A i i ^ 2) + 4 * block A s) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb : 4 * (∑ s : Fin n → Bool, block A s) =
      ∑ _s : Fin n → Bool, ∑ i, ∑ j, if i = j then 0 else A i j ^ 2 := by
    unfold block
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n → Bool))
      (t := Finset.univ (α := Fin n)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n → Bool))
      (t := Finset.univ (α := Fin n)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => four_cuts i j _)
  rw [hb, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [frob_sq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, add_zero]
  exact Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm])

/-- A negative part bound and the sectional Cauchy estimate tested on the cut
itself suffice. No division by a possibly vanishing block is required. -/
theorem missing_matrix {A : Mat n} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hneg : (∑ i, max 0 (-A i i)) ≤ C * a)
    (hcut : ∀ s, block A s ^ 2 ≤ block A s * (a + frob A) *
      (C * ((∑ i, if s i = false then A i i else 0) + (C + 1) * a))) :
    frob A ≤ (4 * C + 1) * (A.trace + (2 * C + 1) * a) := by
  let R := A.trace + (2 * C + 1) * a
  have hf : 0 ≤ frob A := Real.sqrt_nonneg _
  have hab : (∑ i, |A i i|) + a ≤ R := by
    have h : (∑ i, |A i i|) ≤ ∑ i, (A i i + 2 * max 0 (-A i i)) := by
      apply Finset.sum_le_sum
      intro i _
      rcases le_total 0 (A i i) with h|h
      · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]
        linarith
      · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
        linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have tr : A.trace = ∑ i, A i i := rfl
    unfold R
    linarith
  have hab' : 0 ≤ ∑ i, |A i i| := by positivity
  have har : a ≤ R := by linarith
  have hr := ha.trans har
  have hd : (∑ i, A i i ^ 2) ≤ R ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |A i i|) (fun i _ => abs_nonneg _)
    simp only [sq_abs] at h
    exact h.trans (pow_le_pow_left₀ hab' (by linarith) _)
  have hc (s : Fin n → Bool) : block A s ≤ (R + frob A) * (C * R) := by
    have hk : (∑ i, if s i = false then A i i else 0) + (C + 1) * a ≤ R := by
      have h : (∑ i, if s i = false then A i i else 0) ≤
          ∑ i, (A i i + max 0 (-A i i)) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact le_add_of_nonneg_right (le_max_left _ _)
        · linarith [le_max_right 0 (-A i i)]
      rw [Finset.sum_add_distrib] at h
      have tr : A.trace = ∑ i, A i i := rfl
      unfold R
      linarith
    by_cases h : 0 < block A s
    · apply le_of_mul_le_mul_left _ h
      rw [← sq]
      refine (hcut s).trans ?_
      rw [← mul_assoc (block A s) (R + frob A)]
      calc
        _ ≤ block A s * (a + frob A) * (C * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hC) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : a + frob A ≤ R + frob A) h.le)
          (by positivity)
    · exact (le_of_not_gt h).trans (by positivity)
  have hm : frob A ^ 2 ≤ R ^ 2 + 4 * ((R + frob A) * (C * R)) := by
    have h := (partition_sum A).le.trans
      (Finset.sum_le_sum (fun s _ => add_le_add hd (mul_le_mul_of_nonneg_left (hc s)
        (by norm_num : (0 : ℝ) ≤ 4))))
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
    exact le_of_mul_le_mul_left h (by positivity)
  change frob A ≤ (4 * C + 1) * R
  by_contra! hh
  have hpos : 0 < frob A + R :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity) hh) hr
  nlinarith [mul_lt_mul_of_pos_left hh hpos]

open scoped Matrix.Norms.Frobenius in
theorem frob_sub_le (A B : Mat n) : frob (A - B) ≤ frob A + frob B := by
  have e (M : Mat n) : frob M = ‖M‖ := by
    simp [frob, Matrix.frobenius_norm_def, Real.norm_eq_abs,
      Real.sqrt_eq_rpow]
  simp only [e]
  exact norm_sub_le _ _

def topBlock {k : ℕ} (M : Mat (n + k)) : Mat n :=
  M.submatrix (Fin.castAdd k) (Fin.castAdd k)

theorem topBlock_le {k : ℕ} (M : Mat (n + k)) :
    frob (topBlock (n := n) M) ≤ frob M := by
  have aux (u : Fin (n+k) → ℝ) (hu : ∀ i, 0 ≤ u i) :
      (∑ i : Fin n, u (Fin.castAdd k i)) ≤ ∑ i, u i := by
    rw [← Finset.sum_image (g := Fin.castAdd k) (f := u)
      (Fin.castAdd_injective _ _).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu i)
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (aux (fun i => ∑ j, M i j ^ 2) (by intros; positivity))
  apply Finset.sum_le_sum
  intro i _
  exact aux (fun j => M (Fin.castAdd k i) j ^ 2) (by intros; positivity)

theorem row_cost (A : Mat n) :
    (∑ i, Real.sqrt (∑ j, A i j ^ 2)) ≤ Real.sqrt n * frob A := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (∑ j, A i j ^ 2))
  have he (i) : Real.sqrt (∑ j, A i j ^ 2) ^ 2 = ∑ j, A i j ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [he, Finset.card_univ, Fintype.card_fin] at h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]

/-- Absorb the two count inequalities. Here l and b are sums, not union probabilities. -/
theorem widths {l b C x : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) (hC : 0 < C)
    (hx : 0 ≤ x) (hsmall : x ≤ 1 / 32) (hsmall' : C ^ 2 * x ≤ 1 / 2)
    (hret : (l / 4) ^ 2 ≤ x * (l + l ^ 2))
    (hexc : b ^ 2 ≤ C * x * (b + C * (l + b) ^ 2)) :
    l + b ≤ (128 + 2 * C) * x := by
  have hlow : l ≤ 32 * x := by
    rcases hl.eq_or_lt with h|h
    · rw [← h]; positivity
    apply le_of_mul_le_mul_left _ h
    nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg l)]
  rcases (add_nonneg hl hb).eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  nlinarith only [hexc, mul_le_mul_of_nonneg_right hlow h.le,
    mul_le_mul_of_nonneg_right hsmall' (sq_nonneg (l+b)), sq_nonneg l,
    show 0 ≤ C * x * l by positivity]

/-- A common summable majorant for the norm and the one-sided trace. -/
def shellWeight (c : ℝ) (j : ℕ) := ((j : ℝ) ^ 2 + 1) * Real.exp (-c * j)

theorem shell_summable {c : ℝ} (hc : 0 < c) : Summable (shellWeight c) := by
  unfold shellWeight
  simpa [add_mul] using (Real.summable_pow_mul_exp_neg_nat_mul 2 hc).add
    (Real.summable_pow_mul_exp_neg_nat_mul 0 hc)

theorem shell_nonneg (c : ℝ) : 0 ≤ ∑' j, shellWeight c j :=
  tsum_nonneg fun j => by unfold shellWeight; positivity

/-- The exponent in V times the square root of the retained fraction. -/
theorem slice_factor {V q C c : ℝ} (j : ℕ) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hv : V ≤ C * Real.exp (c * j)) (hq : V * q ≤ C * Real.exp (-3 * c * j)) :
    (1 + (j : ℝ)) ^ 2 * V * Real.sqrt q ≤ 2 * C * shellWeight c j := by
  rcases le_total q 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero]
    unfold shellWeight
    positivity
  have h1 : V * Real.sqrt q ≤ C * Real.exp (-c * j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt h, mul_pow, sq (Real.exp _), ← Real.exp_add]
    have he := mul_le_mul hv hq (mul_nonneg hV h) (by positivity)
    rw [mul_mul_mul_comm, ← Real.exp_add] at he
    rw [show c * j + -3 * c * j = -c * j + -c * j by ring] at he
    convert he using 1 <;> ring
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  unfold shellWeight
  have h2 : (1 + (j : ℝ)) ^ 2 ≤ 2 * ((j : ℝ)^2 + 1) := by
    nlinarith [sq_nonneg (1 - (j : ℝ))]
  convert mul_le_mul_of_nonneg_right h2 (show 0 ≤ C * Real.exp (-c * j) by positivity)
    using 1
  ring

end Match
end Diagonal

