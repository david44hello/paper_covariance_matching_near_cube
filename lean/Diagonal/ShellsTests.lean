-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open QuadraticMGF

/-- Both the normalized symmetric dual test and the signed trace test. -/
def Test (A : Mat n) : Prop :=
  (∀ i j, A i j = A j i) ∧ (frob A ≤ 1 ∨ A = 1)

theorem Test.entry {A : Mat n} (h : Test A) (i j : Fin n) : |A i j| ≤ 1 := by
  rcases h.2 with ht|rfl
  · exact (frob_entry _ _ _).trans ht
  simp [Matrix.one_apply]
  split <;> norm_num

def sub (A : Mat (n+1)) (i : Fin (n+1)) := A.submatrix i.succAbove i.succAbove

theorem skip_le (i : Fin (n+1)) (g : Fin (n+1) → ℝ) (hn : ∀ j, 0 ≤ g j) :
    (∑ j, g (i.succAbove j)) ≤ ∑ j, g j := by
  rw [Fin.sum_univ_succAbove g i]
  exact le_add_of_nonneg_left (hn i)

theorem Test.off_sq {A : Mat (n+1)} (h : Test A) (i : Fin (n+1)) :
    ∑ j, (off A i j)^2 ≤ 1 := by
  rcases h.2 with ht|rfl
  · have h1 := skip_le i (fun j => A i j ^ 2) (fun j => sq_nonneg _)
    have h2 := Finset.single_le_sum (f := fun j => ∑ k, (A j k)^2)
      (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← frob_sq] at h2
    exact h1.trans (h2.trans (by nlinarith [show 0 ≤ frob A from Real.sqrt_nonneg _]))
  simp [off,fun j => (i.succAbove_ne j).symm]

theorem sub_frob (A : Mat (n+1)) (i : Fin (n+1)) : frob (sub A i) ≤ frob A := by
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (skip_le i (fun j => ∑ k, A j k ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun j _ =>
    skip_le i (fun k => (A (i.succAbove j) k)^2) (fun _ => sq_nonneg _)

theorem Test.sub {A : Mat (n+1)} (h : Test A) (i : Fin (n+1)) : Test (sub A i) := by
  refine ⟨fun j k => h.1 _ _, ?_⟩
  rcases h.2 with ht|rfl
  · exact Or.inl ((sub_frob A i).trans ht)
  right
  ext j k
  simp [Shells.sub,Matrix.one_apply]

theorem insert_score {A : Mat (n+1)} (ha : Test A) (i : Fin (n+1)) (t : ℝ) (y : V n) :
    scoreAt A (insert i t y) = A i i * (3*(t*t)-1) +
      6*t*lin (off A i) y + scoreAt (sub A i) y := by
  have hi (j) : i ≠ i.succAbove j := (i.succAbove_ne j).symm
  have hji (j) : i.succAbove j ≠ i := i.succAbove_ne j
  have he (j k : Fin n) :
      (1 : Mat (n+1)) (i.succAbove j) (i.succAbove k) = (1 : Mat n) j k := by
    simp [Matrix.one_apply]
  let z := insert i t y
  let F (j k : Fin (n+1)) := A j k * (3 * (z j * z k) - (1 : Mat (n+1)) j k)
  change (∑ j, ∑ k, F j k) = _
  rw [Fin.sum_univ_succAbove _ i]
  simp_rw [Fin.sum_univ_succAbove (F _) i]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k, F i (i.succAbove k)) = 3*t*lin (off A i) y := by
    unfold lin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [F,z,insert,off,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
      Matrix.one_apply,hi,↓reduceIte]
    ring
  have h2 : (∑ j, F (i.succAbove j) i) = ∑ k, F i (i.succAbove k) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F
    rw [ha.1 (i.succAbove j) i, mul_comm (z (i.succAbove j)) (z i)]
    simp [hi,hji]
  have h3 : (∑ j, ∑ k, F (i.succAbove j) (i.succAbove k)) = scoreAt (sub A i) y := by
    simp only [F,z,insert,Fin.insertNth_apply_succAbove,he,scoreAt,sub,Matrix.submatrix_apply]
  rw [h2,h1,h3]
  simp only [F,z,insert,Fin.insertNth_apply_same,Matrix.one_apply_eq]
  ring

def dil (s : V n) (x : V n) : V n := fun j => s j * x j
def scaled (s : V n) (A : Mat n) : Mat n := Matrix.of fun j k => s j * s k * A j k

theorem scale_score (s : V n) (A : Mat n) (x : V n) :
    scoreAt A (dil s x) = scoreAt (scaled s A) x + ∑ j, A j j * (s j^2-1) := by
  unfold scoreAt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : A j j * (s j^2-1) =
      ∑ k, if j = k then A j j * (s j^2-1) else 0 := by simp
  conv_rhs => rhs; rw [hd]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · subst k
    simp [dil,scaled]
    ring
  simp [dil,scaled,h]
  ring

theorem score_id (x : V n) : scoreAt (1 : Mat n) x = Affinity.score x := by
  simp [scoreAt, Matrix.one_apply, Affinity.score,ite_mul,sq]

end Diagonal.Match.Shells

namespace Diagonal.Match.Shells
open QuadraticMGF
variable {n : ℕ} {S : Set (V n)} {D : ℝ} {s : V n}

structure Sizes (s : V n) (D : ℝ) : Prop where
  big : 1 ≤ D
  lo : ∀ j, 1 ≤ s j
  hi : ∀ j, s j ≤ D
  correction : (∑ j, (s j ^ 2 - 1)) ≤ D ^ 2

theorem dil_cont (s : V n) : Continuous (dil s) := by unfold dil; fun_prop

theorem Sizes.sq (h : Sizes s D) (j : Fin n) : 1 ≤ s j ^ 2 ∧ s j ^ 2 ≤ D ^ 2 := by
  constructor
  · nlinarith [h.lo j]
  exact pow_le_pow_left₀ (zero_le_one.trans (h.lo j)) (h.hi j) _

theorem Sizes.scaled_frob (h : Sizes s D) {A : Mat n} (ha : frob A ≤ 1) :
    frob (scaled s A) ≤ D^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [frob_sq]
  have hf : frob A ^ 2 ≤ 1 := by nlinarith [show 0 ≤ frob A from Real.sqrt_nonneg _]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) hf)
  rw [frob_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [scaled, Matrix.of_apply, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [pow_two (D^2)]
  exact mul_le_mul (h.sq j).2 (h.sq k).2 (sq_nonneg _) (sq_nonneg _)

theorem avg_scaled (hs : S ⊆ Q n) (hc : IsClosed S)
    (h : Sizes s D) {A : Mat n} (ha : Test A) (hv : frob A ≤ 1 ∨ Convex ℝ S) :
    avg S (fun y => scoreAt A (dil s y)) ≤ 145 * D^2 * Real.sqrt (fraction S) := by
  have hr := Real.sqrt_nonneg (fraction S)
  by_cases ht : frob A ≤ 1
  · simp_rw [scale_score]
    rw [avg_add hs (score_cont _) continuous_const, avg_const]
    have hq := avg_quadratic hs (scaled s A)
    have he : (∑ j, A j j * (s j^2-1)) ≤ D^2 := by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) h.correction
      exact mul_le_of_le_one_left (sub_nonneg.mpr (h.sq j).1)
        ((le_abs_self _).trans (ha.entry j j))
    linarith only [hq, mul_le_mul_of_nonneg_right (h.scaled_frob ht) hr,
      mul_le_mul_of_nonneg_left he (frac_nn S),
      mul_le_mul_of_nonneg_right (frac_sqrt hs) (sq_nonneg D)]
  have hcv := hv.resolve_left ht
  have hA := ha.2.resolve_left ht
  subst A
  have hpt (y) (hy : y ∈ S) :
      scoreAt 1 (dil s y) ≤ scoreAt 1 y + 3 * D^2 := by
    rw [score_id, score_id]
    apply sub_le_iff_le_add'.mp
    unfold Affinity.score
    rw [← Finset.sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.correction (by norm_num : (0:ℝ) ≤ 3))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hy' : y j ^ 2 ≤ 1 := by
      nlinarith only [sq_abs (y j),pow_le_pow_left₀ (abs_nonneg _) (hs hy j) 2]
    unfold dil
    nlinarith only [mul_le_of_le_one_right (sub_nonneg.mpr (h.sq j).1) hy']
  have hu := avg_mono hs hc.measurableSet ((score_cont _).comp (dil_cont s))
    ((score_cont 1).add continuous_const) hpt
  refine hu.trans ?_
  change avg S (fun y => scoreAt (1 : Mat n) y + 3*D^2) ≤ _
  rw [avg_add hs (score_cont _) continuous_const,avg_const]
  have he : scoreAt (1 : Mat n) = Affinity.score := funext score_id
  rw [he]
  have hd : 1 ≤ D^2 := by nlinarith [h.big]
  linarith only [avg_trace hs hc hcv,mul_le_mul_of_nonneg_right hd hr,
    mul_le_mul_of_nonneg_right (frac_sqrt hs) (sq_nonneg D),hr]

theorem avg_mixed (hs : S ⊆ Q n) (hc : IsClosed S) (h : Sizes s D)
    {u : V n} (hu : (∑ j, u j^2) ≤ 1) {t : ℝ} (ht : |t| ≤ D) :
    avg S (fun y => 6*t*lin u (dil s y)) ≤ 150 * D^2 * Real.sqrt (fraction S) := by
  have hd : 0 < D := zero_lt_one.trans_le h.big
  let v : V n := fun j => u j * s j / D
  have hv : (∑ j, v j^2) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hu
    unfold v
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.sq j).2 (sq_nonneg _)
  have he (y : V n) : lin u (dil s y) = D * lin v y := by
    unfold lin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dil v
    field_simp
  have hl (y : V n) (_ : y ∈ S) : 6*t*lin u (dil s y) ≤
      6*D^2 * (1+(lin v y)^2) := by
    rw [he]
    have h1 : |lin v y| ≤ 1 + (lin v y)^2 := by nlinarith [sq_abs (lin v y)]
    have h2 := mul_le_mul ht h1 (abs_nonneg _) hd.le
    rw [← abs_mul] at h2
    nlinarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hd.le]
  have ha := (lin_cont u).comp (dil_cont s)
  have hb : Continuous (fun y => 1 + (lin v y)^2) := continuous_const.add ((lin_cont v).pow 2)
  refine (avg_mono hs hc.measurableSet (continuous_const.mul ha)
    (continuous_const.mul hb) hl).trans ?_
  change avg S (fun y => 6*D^2 * (1+(lin v y)^2)) ≤ _
  rw [avg_mul,avg_add hs continuous_const (show Continuous (fun y => (lin v y)^2) from (lin_cont v).pow 2),avg_const]
  have hl' := lin_second hs hv
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (frac_sqrt hs) hl') (sq_nonneg D)]

end Diagonal.Match.Shells

namespace Diagonal.Match.Shells
open QuadraticMGF
variable {n : ℕ} {S : Set (V n)} {D : ℝ} {s : V n}

theorem transverse (hs : S ⊆ Q n) (hc : IsClosed S)
    (h : Sizes s D) {A : Mat (n+1)} (ha : Test A)
    (hv : frob A ≤ 1 ∨ Convex ℝ S) (i : Fin (n+1))
    {t : ℝ} (ht : |t| ≤ D) :
    avg S (fun y => scoreAt A (insert i t (dil s y))) ≤
      300 * D^2 * Real.sqrt (fraction S) := by
  have hd : 1 ≤ D^2 := by nlinarith [h.big]
  have he : A i i * (3*(t*t)-1) ≤ 4 * D^2 := by
    have h1 : t^2 ≤ D^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ha.entry _ _)).trans ?_
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hm : Continuous (fun y => 6*t*lin (off A i) (dil s y)) :=
    continuous_const.mul ((lin_cont _).comp (dil_cont _))
  have hq : Continuous (fun y => scoreAt (sub A i) (dil s y)) :=
    (score_cont _).comp (dil_cont _)
  simp_rw [insert_score ha]
  rw [avg_add hs (show Continuous (fun y => A i i * (3*(t*t)-1) + 6*t*lin (off A i) (dil s y)) from continuous_const.add hm) hq, avg_add hs continuous_const hm,avg_const]
  have hv' := hv.imp_left (fun hA => (sub_frob A i).trans hA)
  linarith only [avg_scaled hs hc h (ha.sub i) hv',avg_mixed hs hc h (ha.off_sq i) ht,
    mul_le_mul_of_nonneg_left he (frac_nn S),
    mul_le_mul_of_nonneg_right (frac_sqrt hs) (sq_nonneg D),
    mul_nonneg (sq_nonneg D) (Real.sqrt_nonneg (fraction S))]

end Diagonal.Match.Shells
