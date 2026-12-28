-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsRows
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

def Lip (F : V n → ℝ) (K : ℝ) : Prop :=
  Continuous F ∧ 0 ≤ K ∧ ∀ x y, |F x - F y| ≤ K * N (x-y)

def centered (A : Law (Fin n)) (F : V n → ℝ) :=
  expect A (fun x => F (coords x - bary A))

theorem centered_test {A B : Law (Fin n)} {P : Joint (Fin n)}
    (hc : Couples P A B) {F : V n → ℝ} {K : ℝ} (hl : Lip F K) :
    (centered A F - centered B F)^2 ≤ K^2 * centeredCost P := by
  let U := fun x : Points n => F (coords x - bary A)
  let W := fun x : Points n => F (coords x - bary B)
  let H := fun z : Points n × Points n => U z.1 - W z.2
  have hu : Continuous U := hl.1.comp (coords_cont.sub continuous_const)
  have hw : Continuous W := hl.1.comp (coords_cont.sub continuous_const)
  have hh : Continuous H := (hu.comp continuous_fst).sub (hw.comp continuous_snd)
  have he : expect P H = centered A F - centered B F := by
    change _ = expect A U - expect B W
    rw [← (hc U hu).1,← (hc W hw).2]
    exact integral_sub (test_integrable P (hu.comp continuous_fst))
      (test_integrable P (hw.comp continuous_snd))
  let D := fun j z => (displacement j z - expect P (displacement j)) ^ 2
  have hi (j) : Integrable (D j) (P : Measure (Points n × Points n)) :=
    test_integrable P (((continuous_displacement j).sub continuous_const).pow 2)
  have he' : centeredCost P = expect P (fun z => ∑ j, D j z) :=
    (integral_finsetSum _ (fun j _ => hi j)).symm
  rw [← he,he']
  refine (square_expect P hh).trans ?_
  unfold expect
  rw [← integral_const_mul]
  apply integral_mono (test_integrable P (hh.pow 2))
    ((integrable_finsetSum _ (fun j _ => hi j)).const_mul _)
  intro z
  have ha := pow_le_pow_left₀ (abs_nonneg _)
    (hl.2.2 (coords z.1 - bary A) (coords z.2 - bary B)) 2
  rw [sq_abs,mul_pow,N_sq] at ha
  refine ha.trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [D,hc.displacement_mean,Pi.sub_apply,displacement,coords]
  ring

namespace Row
variable {f : Density (n+1)} {i : Fin (n+1)} {s e C K : ℝ} (D : Row f i s e)

theorem center_bound (hs : 1 ≤ s) (hC : 1 ≤ C) (h : Chords D C)
    {F : V n → ℝ} (hl : Lip F K) {t : ℝ} (ht : t ∈ D.S.I) :
    |centered (D.S.A t) F - centered (D.S.A 0) F| ≤ K * (C*s*D.r t) := by
  have h0 := D.zero
  have hm : min 0 t ∈ D.S.I := by rcases le_total 0 t with h | h <;> simp [h,h0,ht]
  have hn : max 0 t ∈ D.S.I := by rcases le_total 0 t with h | h <;> simp [h,h0,ht]
  obtain ⟨P,hp⟩ := h _ hm _ hn min_le_max
  have he := (centered_test hp.endpoints hl).trans (mul_le_mul_of_nonneg_left
    (hp.endpoints.centering.le.trans hp.upper) (sq_nonneg _))
  have h1 : 0 ≤ pathLength (min 0 t) (max 0 t) D.S.g :=
    integral_nonneg (speed_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith) (sq_nonneg (s:ℝ)))
      (pow_le_pow_left₀ h1 (D.length t ht) 2) (sq_nonneg _) (by positivity)) (sq_nonneg K)
  have hk := hl.2.1
  have hs' : 0 < s := by linarith
  have hc : 0 < C := by linarith
  have hr := D.nn t
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  rcases le_total 0 t with h' | h'
  · rw [min_eq_left h',max_eq_right h'] at he h2
    rw [← neg_sub, neg_sq]
    linarith only [he,h2]
  rw [min_eq_right h',max_eq_left h'] at he h2
  linarith only [he,h2]

def value (t : ℝ) (F : V n → ℝ) := expect (D.S.A t) (fun x => F (coords x))

theorem compare (hs : 1 ≤ s) (hC : 1 ≤ C) (h : Chords D C)
    {F : V n → ℝ} (hl : Lip F K) {t : ℝ} (ht : t ∈ D.S.I) (b : V n) :
    |D.value t F - D.value 0 (fun y => F (y+b))| ≤
      K * (C*s*D.r t + N ((D.M t-D.M 0)-b)) := by
  let G := fun y => F (y+D.M t)
  have hG : Lip G K := by
    refine ⟨hl.1.comp (continuous_id.add continuous_const),hl.2.1,fun x y => ?_⟩
    simpa only [add_sub_add_right_eq_sub] using hl.2.2 (x+D.M t) (y+D.M t)
  have h1 : centered (D.S.A t) G = D.value t F := by
    simp [centered,G,M,value]
  have h2 := D.center_bound hs hC h hG ht
  rw [h1] at h2
  rw [mul_add]
  refine (abs_sub_le _ (centered (D.S.A 0) G) _).trans (add_le_add h2 ?_)
  have hc := hl.1
  have hu : Continuous (fun x : Points n => G (coords x - D.M 0)) :=
    hG.1.comp (coords_cont.sub continuous_const)
  have hw : Continuous (fun x : Points n => F (coords x + b)) :=
    hc.comp (coords_cont.add continuous_const)
  let A := D.S.A 0
  have hi := test_integrable A hu
  have hj := test_integrable A hw
  unfold centered value expect
  erw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hi.sub hj).norm (integrable_const (K*N ((D.M t-D.M 0)-b))) ?_).trans ?_)
  · intro x
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    have hx := hl.2.2 (coords x-D.M 0+D.M t) (coords x+b)
    rw [show coords x-D.M 0+D.M t-(coords x+b) = D.M t-D.M 0-b by abel] at hx
    exact hx
  simp

end Row
end Diagonal.Paths
