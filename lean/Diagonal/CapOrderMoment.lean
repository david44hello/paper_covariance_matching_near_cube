-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderPair

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

theorem two_free (i j : Fin (n+2)) (hij : i ≠ j) (b : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    2 * cutInt b (fun z : V (n+2) => f (z i) (z j)) =
      L (fun x y => f x y * P n (b-x-y)) / 2 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hc : Continuous (fun z : V (n+2) => f (z i) (z (i.succAbove k))) :=
    hf.comp (show Continuous (fun z : V (n+2) => (z i,z (i.succAbove k))) by fun_prop)
  rw [slice i b hc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Match.insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  unfold L
  rw [← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hc' : Continuous (fun z : V (n+1) => f x (z k)) :=
    hf.comp (show Continuous (fun z : V (n+1) => (x,z k)) by fun_prop)
  dsimp only
  rw [slice k (b-x) hc']
  simp only [Match.insert,Fin.insertNth_apply_same,cutInt,integral_const_mul,P_eq]

theorem pair_formula (hn : 6 ≤ n) {s p : ℝ} (hs : 0 < s) (hp : tail n s = p)
    (i j : Fin n) :
    (1-p) * (1 - M n s) i j =
      if i = j then D (n-2) (s*Real.sqrt n) else B (n-2) (s*Real.sqrt n) := by
  have hex : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨m,rfl⟩ := hex
  rw [← moment_eq hs hp i j, sym_cut (by omega) hs (by fun_prop) (by intro x; simp)]
  have hm : 3 ≤ m := by omega
  split
  · rename_i he
    subst j
    obtain ⟨k,hk⟩ := exists_ne i
    rw [Matrix.one_apply_eq, Nat.add_sub_cancel, ← D_eq hm]
    have h := two_free k i hk (s*Real.sqrt (m+2:ℕ)) (fun _ y => 3*y^2-1)
      (by unfold Function.uncurry; fun_prop)
    simpa only [sq, mul_assoc] using h
  · rename_i he
    rw [Matrix.one_apply_ne he, Nat.add_sub_cancel, ← B_eq hm]
    simpa only [sub_zero] using two_free i j he (s*Real.sqrt (m+2:ℕ)) (fun x y => 3*x*y)
      (by unfold Function.uncurry; fun_prop)


theorem T_eq (hn : 6 ≤ n) {s p : ℝ} (hs : 0 < s) (hp : tail n s = p) :
    T n s = n * D (n-2) (s*Real.sqrt n) := by
  rw [trace_eq hs hp, Matrix.trace, Finset.mul_sum]
  simp only [Matrix.diag_apply,pair_formula hn hs hp,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem comparison (hn : 6 ≤ n) {s p : ℝ} (hs : 0 < s) (hp : tail n s = p)
    (hb : 3 ≤ s * Real.sqrt n) (_ha : p < 1) :
    T n s ≤ R n s ∧ R n s ≤ 3 * T n s ∧
      covError (raw n s) * (1-p) ≤ 3 * T n s := by
  let d := D (n-2) (s*Real.sqrt n)
  have hd : d ≤ B (n-2) (s*Real.sqrt n) := D_le (by omega) hb
  have hu : B (n-2) (s*Real.sqrt n) ≤ 3*d := B_le (by omega) hb
  have hnn : 0 ≤ d := by linarith
  have he (i j : Fin n) : d ≤ (1-p) * (1 - M n s) i j ∧
      (1-p) * (1 - M n s) i j ≤ 3*d := by
    rw [pair_formula hn hs hp]
    split
    · change d ≤ d ∧ d ≤ 3*d
      constructor <;> linarith
    · exact ⟨hd,hu⟩
  have ht : T n s = n*d := T_eq hn hs hp
  have hn' : 0 < (n:ℝ) := by positivity
  rw [ht, projection_eq (by omega) hs hp, defect, ← mul_div_assoc, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ hn']
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => (he i j).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [h]
  · rw [div_le_iff₀ hn']
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => (he i j).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [h]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,covError, Real.sq_sqrt (by positivity), Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    have h (i j : Fin n) : ((3:ℝ) • cov (raw n s)-1) i j ^2 * (1-p)^2 ≤ (3*d)^2 := by
      have hh := pow_le_pow_left₀ (hnn.trans (he i j).1) (he i j).2 2
      simp only [Matrix.sub_apply,M] at *
      linarith only [hh]
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    linarith only [hh]

end Diagonal.Transition.CapOrder
