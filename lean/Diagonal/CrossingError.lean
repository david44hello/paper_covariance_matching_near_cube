-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingTuple

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

theorem prod_diff {α : Type*} (s : Finset α) (f g w e : α → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hf : ∀ i, |f i| ≤ w i) (hg : ∀ i, |g i| ≤ w i)
    (hd : ∀ i, |f i - g i| ≤ w i * e i) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (∏ i ∈ s, w i) * ∑ i ∈ s, e i := by
  classical
  have hw (i) := (abs_nonneg _).trans (hf i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, Finset.abs_prod]
    refine (add_le_add
      (mul_le_mul (hd i) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (hw i) (he i)))
      (mul_le_mul (hg i) ih (abs_nonneg _) (hw i))).trans_eq ?_
    ring

variable (P : Sq n) (a : Fin k → Fin n)

def U (i : Fin n) (x : V n) := L P i x / rowLen P i
def Zt (x : V n) := 2 + 2 * (k:ℝ) + ∑ j, U P (a j) x
def err (i : Fin k) := radiusJ P a i / rowLen P (a i) + rowLen P (a i)
def wt := ∏ i, rowLen P (a i)

theorem U_nn (i : Fin n) (x : V n) : 0 ≤ U P i x :=
  div_nonneg (L_nn P i x) (row_nn P i)

theorem U_mul (i : Fin n) (x : V n) : U P i x * rowLen P i = L P i x := by
  rcases (row_nn P i).eq_or_lt with h|h
  · have hz : off P i = 0 := by
      ext j
      exact abs_nonpos_iff.mp ((off_le P i j).trans_eq h.symm)
    simp [L,hz,← h]
  exact div_mul_cancel₀ _ h.ne'

theorem radius_nn (i : Fin k) : 0 ≤ radiusJ P a i := by unfold radiusJ; positivity

theorem err_nn (i : Fin k) : 0 ≤ err P a i :=
  add_nonneg (div_nonneg (radius_nn _ _ _) (row_nn _ _)) (row_nn _ _)

theorem Zt_lb (x : V n) : 1 ≤ Zt P a x := by
  have h : 0 ≤ ∑ i, U P (a i) x := Finset.sum_nonneg fun i _ => U_nn _ _ _
  unfold Zt
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem radius_le (i : Fin k) :
    radiusJ P a i ≤ (1 + 2 * (k:ℝ)) * rowLen P (a i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => off_le P (a i) (a j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold radiusJ
  linarith [entry_le P (a i) (a i)]

theorem L_le (i : Fin k) (x : V n) :
    L P (a i) x + radiusJ P a i ≤ Zt P a x * rowLen P (a i) := by
  have h := Finset.single_le_sum (f := fun j => U P (a j) x)
    (fun j _ => U_nn P (a j) x) (Finset.mem_univ i)
  have h' := mul_le_mul_of_nonneg_right h (row_nn P (a i))
  rw [U_mul] at h'
  unfold Zt
  linarith [radius_le P a i, row_nn P (a i)]

theorem chance_prod (x : V n) (t : Fin k → ℝ)
    (ht : ∀ i, |t i - 1| ≤ radiusJ P a i) :
    |(∏ i, chance (t i) (off P (a i) ⬝ᵥ x)) - ∏ i, L P (a i) x| ≤
      (wt P a * ∑ i, err P a i) * Zt P a x ^ (k+1) := by
  have hZ := Zt_lb P a x
  have hz := zero_le_one.trans hZ
  have hL (i : Fin k) : L P (a i) x ≤ Zt P a x * rowLen P (a i) :=
    (le_add_of_nonneg_right (radius_nn P a i)).trans (L_le P a i x)
  refine (prod_diff _ _ _ (fun i => Zt P a x * rowLen P (a i))
    (fun i => Zt P a x * err P a i) (fun i => mul_nonneg hz (err_nn _ _ _)) ?_ ?_ ?_).trans_eq ?_
  · intro i
    rw [abs_of_nonneg (chance_mem _ _).1]
    exact (chance_error _ _).1.trans ((add_le_add le_rfl (ht i)).trans (L_le P a i x))
  · intro i
    rw [abs_of_nonneg (L_nn _ _ _)]
    exact hL i
  · intro i
    refine (chance_error _ _).2.trans ((add_le_add (ht i)
      (pow_le_pow_left₀ (L_nn _ _ _) (hL i) 2)).trans ?_)
    have hr := row_nn P (a i)
    have he : radiusJ P a i = rowLen P (a i) * (radiusJ P a i / rowLen P (a i)) := by
      rcases hr.eq_or_lt with h|h
      · rw [← h, zero_mul]
        have h' := radius_le P a i
        rw [← h,mul_zero] at h'
        exact le_antisymm h' (radius_nn _ _ _)
      exact (mul_div_cancel₀ _ h.ne').symm
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hZ (n := 2)) (radius_nn P a i)
    rw [one_mul] at hh
    refine (add_le_add hh le_rfl).trans_eq ?_
    unfold err
    rw [he]
    rcases hr.eq_or_lt with h|h
    · simp [← h]
    field_simp

  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, wt, pow_succ]
    ring

@[fun_prop] theorem U_cont (i : Fin n) : Continuous (U P i) := (L_cont P i).div_const _
@[fun_prop] theorem Zt_cont : Continuous (Zt P a) := by unfold Zt; fun_prop

theorem mgf (i : Fin n) (t : ℝ) :
    avg (fun x => Real.exp (t * U P i x)) ≤ 2 * Real.exp (t^2/2) := by
  let r := rowLen P i
  let v := fun c : ℝ => (c / r) • off P i
  have hv (c : ℝ) (hc : c^2 ≤ t^2) :
      avg (fun x => Real.exp (v c ⬝ᵥ x)) ≤ Real.exp (t^2/2) := by
    refine (Linear.mgf_bounds (v c)).2.trans (Real.exp_le_exp.mpr ?_)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    change v c ⬝ᵥ v c ≤ _
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq]
    refine (mul_le_mul_of_nonneg_left (off_sq P i) (sq_nonneg (c / r))).trans ?_
    rw [← mul_pow]
    rcases (row_nn P i).eq_or_lt with h|h
    · simp [← h, sq_nonneg]
    rw [div_mul_cancel₀ _ h.ne']
    exact hc
  let f := fun c (x : V n) => Real.exp (v c ⬝ᵥ x)
  have hf (c) : Continuous (f c) := by unfold f dotProduct; fun_prop
  have ha := hv (t/2) (by nlinarith [sq_nonneg t])
  have hb := hv (-t/2) (by nlinarith [sq_nonneg t])
  rw [two_mul]
  refine le_trans (avg_mono (good_cont (by fun_prop))
    (good_cont ((hf (t/2)).add (hf (-t/2)))) ?_) ?_
  · intro x _
    simp only [U,L,f,v,smul_dotProduct,smul_eq_mul,r]
    rcases le_total 0 (off P i ⬝ᵥ x) with h|h
    · rw [abs_of_nonneg h, show t * (off P i ⬝ᵥ x / 2 / rowLen P i) =
        t/2/rowLen P i * (off P i ⬝ᵥ x) by ring]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, show t * (-(off P i ⬝ᵥ x) / 2 / rowLen P i) =
        -t/2/rowLen P i * (off P i ⬝ᵥ x) by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · change avg (fun x => f (t/2) x + f (-t/2) x) ≤ _
    rw [avg_add (good_cont (hf _)) (good_cont (hf _))]
    exact add_le_add ha hb

/-- Jensen applied before integration, with the sum of the coefficients as scale. -/
theorem mgf_sum {α : Type*} [Fintype α] (j : α → Fin n) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) {K : ℝ} (hK : ∑ i, w i ≤ K) :
    avg (fun x => Real.exp (∑ i, w i * U P (j i) x)) ≤ 2 * Real.exp (K^2/2) := by
  let S := ∑ i, w i
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => hw i
  rcases hs.eq_or_lt with h|h
  · have hz (i) : w i = 0 := le_antisymm ((Finset.single_le_sum
      (f := w) (fun l _ => hw l) (Finset.mem_univ i)).trans_eq h.symm) (hw i)
    simp only [hz, zero_mul, Finset.sum_const_zero, Real.exp_zero, avg_const]
    linarith [Real.one_le_exp (show 0 ≤ K^2/2 by positivity)]
  let p := fun i => w i / S
  have hp (i) : 0 ≤ p i := div_nonneg (hw i) h.le
  have hm : ∑ i, p i = 1 := by unfold p; rw [← Finset.sum_div, div_self h.ne']
  let f := fun i (x : V n) => p i * Real.exp (S * U P (j i) x)
  have hf (i) : Continuous (f i) := by unfold f; fun_prop
  refine (avg_mono (good_cont (by fun_prop)) (good_cont (continuous_finsetSum
    Finset.univ fun i _ => hf i)) ?_).trans ?_
  · intro x _
    have hh := convexOn_exp.map_sum_le (t := Finset.univ)
      (p := fun i => S * U P (j i) x) (fun i _ => hp i) hm (fun _ _ => mem_univ _)
    simp only [smul_eq_mul, p, ← mul_assoc, div_mul_cancel₀ _ h.ne'] at hh
    simpa only [f,p,← mul_assoc] using hh
  rw [avg_sum Finset.univ f (fun i _ => good_cont (hf i))]
  calc
    _ ≤ ∑ i, p i * (2 * Real.exp (K^2/2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold f
      rw [avg_mul]
      refine mul_le_mul_of_nonneg_left ((mgf P (j i) S).trans ?_) (hp i)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.le hK 2) (by norm_num))) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul,hm,one_mul]

def C (k : ℕ) := ((k+1).factorial : ℝ) * Real.exp (2 + 2*(k:ℝ)) *
    (2 * Real.exp ((k:ℝ)^2/2))

theorem C_nn : 0 ≤ C k := by unfold C; positivity

theorem moment_Z :
    avg (fun x => Zt P a x ^ (k+1)) ≤ C k := by
  have h := mgf_sum P a (fun _ => 1) (fun _ => zero_le_one) (K := k) (by simp)
  let c := ((k+1).factorial : ℝ) * Real.exp (2 + 2*(k:ℝ))
  simp only [one_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ c by unfold c; positivity)
  rw [← avg_mul] at hh
  refine (avg_mono (good_cont (by fun_prop)) (good_cont (by fun_prop)) ?_).trans hh
  intro x _
  have hz := Real.pow_div_factorial_le_exp _ (zero_le_one.trans (Zt_lb P a x)) (k+1)
  rw [div_le_iff₀ (by positivity)] at hz
  refine hz.trans_eq ?_
  unfold Zt c
  rw [Real.exp_add]
  ring

def fee (i : Fin n) := |P i i| / rowLen P i + rowLen P i
def pair (i j : Fin n) := 2 * |off P i j| / rowLen P i + flag (i = j)
def charge := (∑ i, fee P (a i)) + ∑ i, ∑ j, if i = j then 0 else pair P (a i) (a j)

theorem fee_nn (i : Fin n) : 0 ≤ fee P i :=
  add_nonneg (div_nonneg (abs_nonneg _) (row_nn _ _)) (row_nn _ _)
theorem pair_nn (i j : Fin n) : 0 ≤ pair P i j :=
  add_nonneg (div_nonneg (by positivity) (row_nn _ _)) (flag_mem _).1
theorem wt_nn : 0 ≤ wt P a := Finset.prod_nonneg fun _ _ => row_nn _ _

theorem charge_ge : (∑ i, err P a i) ≤ charge P a := by
  unfold charge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [err,radiusJ,add_div,add_right_comm,fee,Finset.mul_sum,Finset.sum_div]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  split
  · subst j; simp [off]
  · exact le_add_of_nonneg_right (flag_mem _).1

theorem charge_repeat (h : ¬Function.Injective a) : 1 ≤ charge P a := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  have hh (l m : Fin k) : 0 ≤ if l = m then (0:ℝ) else pair P (a l) (a m) := by
    split
    · exact le_rfl
    · exact pair_nn _ _ _
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => fee_nn _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => hh l m)
    (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun m _ => hh i m) (Finset.mem_univ j))
  simp [hne,hij,pair,off,flag]

def target (x : V n) := ∏ i, L P (a i) x
open scoped Classical in
def factorialTerm := if Function.Injective a then avg (joint P a) else 0

@[fun_prop] theorem target_cont : Continuous (target P a) := by unfold target; fun_prop

theorem tuple_error :
    |factorialTerm P a - avg (target P a)| ≤ wt P a * charge P a * C k := by
  have hn := (Finset.sum_nonneg fun i _ => err_nn P a i).trans (charge_ge P a)
  have hw := wt_nn P a
  have hm := mul_le_mul_of_nonneg_left (moment_Z P a) (mul_nonneg hw hn)
  rw [← avg_mul] at hm
  unfold factorialTerm
  split
  next ha =>
    obtain ⟨hi,he⟩ := resample (selected a) (joint_good P a)
    rw [← he]
    refine (avg_err hi (good_cont (target_cont _ _)) (good_cont (by fun_prop)) ?_).trans hm
    intro x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (charge_ge P a) hw)
      (pow_nonneg (zero_le_one.trans (Zt_lb P a x)) _))
    have h₁ := chance_prod P a x (fun i => 1 + radiusJ P a i)
      (by intro i; simp [abs_of_nonneg (radius_nn P a i)])
    have h₂ := chance_prod P a x (fun i => 1 - radiusJ P a i)
      (by intro i; simp [abs_of_nonneg (radius_nn P a i)])
    have hs := sandwich P a ha hx
    unfold target
    exact abs_le.mpr ⟨(abs_le.mp h₁).1.trans (sub_le_sub hs.1 le_rfl),
      (sub_le_sub hs.2 le_rfl).trans (abs_le.mp h₂).2⟩
  next ha =>
    rw [← avg_const n 0]
    refine (avg_err (good_cont continuous_const) (good_cont (target_cont _ _))
      (good_cont (by fun_prop)) ?_).trans hm
    intro x _
    rw [zero_sub, abs_neg, target, abs_of_nonneg (Finset.prod_nonneg fun _ _ => L_nn _ _ _)]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => L_nn P (a i) x) (fun i _ =>
        (le_add_of_nonneg_right (radius_nn P a i)).trans (L_le P a i x))
    rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm] at h
    exact h.trans (mul_le_mul (le_mul_of_one_le_right hw (charge_repeat P a ha))
      (pow_le_pow_right₀ (Zt_lb P a x) (Nat.le_succ _))
      (pow_nonneg (zero_le_one.trans (Zt_lb P a x)) _) (mul_nonneg hw hn))

end Diagonal.Transition.Crossing
