-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.ShapeDirection
public import Diagonal.Rotations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

namespace Diagonal.Shape
open Envelope Transition
variable {n k : ℕ} {D : Sq n} {B : Blocks n k} {C : Sq k}

def sgn (a : ℝ) := if 0 ≤ a then (1:ℝ) else -1
def ramp (p v : V k) := fun i => sgn (v i) * Real.sqrt (p i)

theorem ramp_id {v q : V k} (hv : ∀ i, |v i| = Real.sqrt (q i)) : ramp q v = v := by
  ext i
  rw [ramp,← hv,sgn]
  split
  · next h => rw [abs_of_nonneg h,one_mul]
  · next h => rw [abs_of_neg (not_le.mp h),neg_one_mul,neg_neg]

theorem sign_le {F : V n → ℝ} (v u : V n) (hf : ∀ x, F x = x ⬝ᵥ (D *ᵥ x))
    (hd : D.PosSemidef) : F v ≤ F (v+u) ∨ F v ≤ F (v-u) := by
  have hu : 0 ≤ u ⬝ᵥ (D *ᵥ u) := by simpa using hd.dotProduct_mulVec_nonneg u
  simp only [hf,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
  by_contra! h
  linarith only [hu,h.1,h.2]

open Classical in
def extend (B : Blocks n k) (v : V k) (i : Fin n) :=
  if h : Correction.retained B i then sgn (v h.choose) / Real.sqrt n else 0

open Classical in
def extra (B : Blocks n k) (i : Fin n) :=
  if Correction.retained B i then 0 else 1 / Real.sqrt n

theorem extend_mem (v : V k) {j : Fin k} {i : Fin n} (hi : i ∈ B.J j) :
    extend B v i = sgn (v j) / Real.sqrt n := by
  have hr : Correction.retained B i := ⟨j,hi⟩
  rw [extend,dite_eq_left hr]
  have hj : hr.choose = j := by
    by_contra h
    exact Finset.disjoint_left.mp (B.disjoint h) hr.choose_spec hi
  rw [hj]

theorem both_signed (B : Blocks n k) (v : V k) :
    Signed (extend B v + extra B) ∧ Signed (extend B v - extra B) := by
  have h (i : Fin n) : |extend B v i + extra B i| = 1 / Real.sqrt n ∧
      |extend B v i - extra B i| = 1 / Real.sqrt n := by
    by_cases hi : Correction.retained B i
    · rw [extra,ite_eq_left hi,add_zero,sub_zero,extend,dite_eq_left hi,abs_div,
        abs_of_nonneg (Real.sqrt_nonneg n)]
      unfold sgn
      split <;> simp
    simp [extend,extra,hi,abs_of_nonneg (Real.sqrt_nonneg n)]
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem block_extend (B : Blocks n k) (v : V k) :
    B.Uᵀ *ᵥ extend B v = ramp B.propn v := by
  ext j
  rw [block_sum,ramp,Blocks.propn,Real.sqrt_div (Nat.cast_nonneg _)]
  rw [Finset.sum_congr (s₂ := B.J j) (f := extend B v)
    (g := fun _ => sgn (v j) / Real.sqrt n) rfl (fun _ hi => extend_mem v hi)]
  rw [Finset.sum_const,nsmul_eq_mul]
  by_cases h : (B.J j).card = 0
  · simp [h]
  have hn : 0 < n := by
    have hh : (B.J j).card ≤ n := by simpa using Finset.card_le_univ (B.J j)
    omega
  have hs : 0 < ((B.J j).card:ℝ) := by positivity
  have he := Real.sq_sqrt hs.le
  field_simp
  nlinarith only [congrArg (fun r => r * sgn (v j)) he]

theorem retain_value (B : Blocks n k) (D : Sq n) (v : V k) :
    extend B v ⬝ᵥ (B.retain D *ᵥ extend B v) = extend B v ⬝ᵥ (D *ᵥ extend B v) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : Correction.retained B i <;> by_cases hj : Correction.retained B j <;>
    unfold Correction.retained at hi hj <;> simp [Blocks.retain,extend,Correction.retained,hi,hj,-not_exists]

/-- Extend signs on the blocks to all coordinates. One of the two choices
of a common sign on omitted coordinates is at least as good as zero there. -/
theorem from_blocks (hn : 0 < n) (hd : D.PosSemidef) (B : Blocks n k) (C : Sq k) (v : V k) :
    ∃ u : V n, Signed u ∧
      ramp B.propn v ⬝ᵥ (C *ᵥ ramp B.propn v) - ‖B.retain D - B.lift C‖ ≤ u ⬝ᵥ (D *ᵥ u) := by
  let w := extend B v
  let z := extra B
  have hw : ∑ i, w i ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ) / n) ?_).trans (uniform_mass_aux hn)
    intro i _
    by_cases hi : Correction.retained B i
    · simp only [w,extend,dite_eq_left hi,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),sgn]
      split <;> norm_num
    simp [w,extend,hi]
  have hform : ∀ X : Sq n, |w ⬝ᵥ (X *ᵥ w)| ≤ ‖X‖ := by
    intro X
    have hh := RankOne.bilinear_le X w w
    have hs : Real.sqrt ((∑ i, w i^2)*(∑ i, w i^2)) ≤ 1 := by
      rw [← sq,Real.sqrt_sq (by positivity)]
      exact hw
    have hu := hh.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hs)
    rw [← Correction.mv_frob]
    simpa only [dotProduct,mulVec,Finset.mul_sum,mul_assoc,Match.frob] using hu
  have he : w ⬝ᵥ (B.lift C *ᵥ w) = ramp B.propn v ⬝ᵥ (C *ᵥ ramp B.propn v) := by
    rw [Blocks.lift,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    unfold w
    rw [block_extend]
  have hh := (abs_le.mp (hform (B.retain D - B.lift C))).1
  rw [sub_mulVec,dotProduct_sub,he,show w ⬝ᵥ (B.retain D *ᵥ w) = w ⬝ᵥ (D *ᵥ w) from
    retain_value _ _ _] at hh
  have hs := both_signed B v
  rcases sign_le (F := fun x => x ⬝ᵥ (D *ᵥ x)) w z (fun _ => rfl) hd with h|h
  · exact ⟨w+z,hs.1,by linarith only [hh,h]⟩
  exact ⟨w-z,hs.2,by linarith only [hh,h]⟩
where
  uniform_mass_aux (h : 0 < n) : (∑ _i : Fin n, (1:ℝ)/n) ≤ 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end Diagonal.Shape
