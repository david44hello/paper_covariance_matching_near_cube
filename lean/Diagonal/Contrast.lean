-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Frames
public import Diagonal.StripModel
public import Diagonal.NearPair

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace PeakProof
open StripProof
variable {n : ℕ} {f : Density n} {i j : Fin n} {p : ℝ}

/-- Coordinate pair contribution to the deficit. -/
def pairDeficit (f : Density n) (i j : Fin n) :=
  1 - 3 * cov f i i + (1 - 3 * cov f j j)

/-- Variance of the half-difference, or half-sum when the sign is positive. -/
def transverse (f : Density n) (i j : Fin n) (s : Bool) :=
  (cov f i i + cov f j j + 2 * (if s then cov f i j else -cov f i j)) / 4

def loss (f : Density n) (p : ℝ) (i j : Fin n) (s : Bool) :=
  2 * p * (transverse (uniform (strip p i j s)) i j (!s) - transverse f i j (!s))

def gain (f : Density n) (p : ℝ) (i j : Fin n) (s : Bool) :=
  2 * p * (transverse f i j s - transverse (uniform (strip p i j s)) i j s)

theorem pairDeficit_le (hd : ∀ i, 3 * cov f i i ≤ 1) (hij : i ≠ j) :
    pairDeficit f i j ≤ Z f := by
  let r := fun i => 1 - 3 * cov f i i
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin n)))
    (f := r) (fun k _ _ => sub_nonneg.mpr (hd k))
  rw [Finset.sum_pair hij] at h
  have he : ∑ k, r k = Z f := by
    simp only [r, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  exact h.trans_eq he

theorem model_pair (hp : 0 < p) (hp' : p < 1) (hij : i ≠ j) (s : Bool) :
    pairDeficit (uniform (strip p i j s)) i j = modelZ p := by
  obtain ⟨hr,hr',he⟩ := radius_facts hp hp'
  have ha : 0 < 1 - radius p := by linarith
  have ha' : 1 - radius p < 1 := by linarith
  have hm : 1 - (1 - radius p)*(1 - radius p) = p := by nlinarith
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => exact (hij (Subsingleton.elim _ _)).elim
  | n + 2 =>
    have hi := band_axis hij s ha ha' ha ha'
    have hj := band_axis hij.symm s ha ha' ha ha'
    rw [hm] at hi
    rw [hm, band_swap] at hj
    rw [← band_is_strip i j s ha rfl, modelZ, eq_div_iff hp.ne', mul_comm, pairDeficit]
    linarith only [hi,hj]

theorem transverse_nonneg (hf : IsLaw f) (i j : Fin n) (s : Bool) :
    0 ≤ transverse f i j s := by
  have hs : cov f j i = cov f i j :=
    congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hf.cov_posDef.isHermitian).eq i) j
  have psd := hf.cov_posDef.posSemidef.submatrix ![i,j]
  cases s
  · have h := psd.dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs] at h
    simp only [transverse, Bool.false_eq_true, ite_false]
    linarith
  · have h := psd.dotProduct_mulVec_nonneg ![(1 : ℝ), 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs] at h
    simp only [transverse, ite_true]
    linarith

theorem objective (hd : ∀ i, 3 * cov f i i ≤ 1) (hp : 0 < p) (hp' : p < 1)
    (hij : i ≠ j) (s : Bool) :
    3 * (loss f p i j s - gain f p i j s) ≤ p * (Z f - modelZ p) := by
  have h := mul_le_mul_of_nonneg_left (pairDeficit_le hd hij) hp.le
  rw [← model_pair hp hp' hij s]
  unfold pairDeficit at *
  cases s <;> simp only [loss, gain, transverse, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false] <;> linarith only [h]

theorem gain_le (hp : 0 < p) (hp' : p < 1) (i j : Fin n) (s : Bool) :
    gain f p i j s ≤ 2 * p * transverse f i j s := by
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (transverse_nonneg (strip_body hp hp' i j s).isLaw i j s)) (by positivity)

def deviation (f : Density n) (i : Fin n) := Real.sqrt (cov f i i)
def gamma (f : Density n) (i j : Fin n) :=
  |cov f i j| / (deviation f i * deviation f j)
def angle (f : Density n) (i j : Fin n) := Real.sqrt (1 - gamma f i j ^ 2)
def reflected (f : Density n) (i j : Fin n) : Bool := decide (cov f i j < 0)

theorem coord_pos (hf : IsLaw f) (i : Fin n) : 0 < cov f i i := by
  have h := hf.cov_posDef.2 (x := Finsupp.single i 1) (by simp)
  simpa using h

theorem dev_pos (hf : IsLaw f) (i : Fin n) : 0 < deviation f i :=
  Real.sqrt_pos.mpr (coord_pos hf i)

theorem dev_sq (hf : IsLaw f) (i : Fin n) : deviation f i ^ 2 = cov f i i :=
  Real.sq_sqrt (coord_pos hf i).le

theorem dev_le (hf : IsLaw f) (hd : ∀ i, 3 * cov f i i ≤ 1) (i : Fin n) :
    deviation f i ≤ 1 / Real.sqrt 3 := by
  apply (sq_le_sq₀ (dev_pos hf i).le (by positivity)).mp
  rw [dev_sq hf, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith [hd i]

theorem gamma_bounds (hf : IsLaw f) (i j : Fin n) : 0 ≤ gamma f i j ∧ gamma f i j ≤ 1 := by
  have hv := mul_pos (dev_pos hf i) (dev_pos hf j)
  have hdet := (hf.cov_posDef.posSemidef.submatrix ![i,j]).det_nonneg
  have hs : cov f j i = cov f i j :=
    congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hf.cov_posDef.isHermitian).eq i) j
  rw [Matrix.det_fin_two] at hdet
  simp [hs] at hdet
  refine ⟨div_nonneg (abs_nonneg _) hv.le, (div_le_one hv).mpr ?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) hv.le).mp
  rw [sq_abs, mul_pow, dev_sq hf, dev_sq hf]
  nlinarith

theorem pair_failure (hf : IsLaw f) (h : ¬ Pair f (9 / 10)) :
    ∃ i j, i ≠ j ∧ 9 / 10 < gamma f i j := by
  unfold Pair at h
  push Not at h
  obtain ⟨i,j,hij,he⟩ := h
  refine ⟨i,j,hij,(lt_div_iff₀ (mul_pos (dev_pos hf i) (dev_pos hf j))).mpr ?_⟩
  rwa [Real.sqrt_mul (coord_pos hf i).le] at he

theorem reflected_variance (hf : IsLaw f) (i j : Fin n) :
    transverse f i j (reflected f i j) =
    (deviation f i ^ 2 + deviation f j ^ 2 -
      2 * gamma f i j * deviation f i * deviation f j) / 4 := by
  have h : gamma f i j * (deviation f i * deviation f j) = |cov f i j| :=
    div_mul_cancel₀ _ (mul_pos (dev_pos hf i) (dev_pos hf j)).ne'
  rw [dev_sq hf, dev_sq hf, mul_assoc (2 * gamma f i j), mul_assoc, h]
  by_cases hs : cov f i j < 0
  · simp [transverse, reflected, hs, abs_of_neg hs, sub_eq_add_neg]
  · simp [transverse, reflected, hs, abs_of_nonneg (not_lt.mp hs), sub_eq_add_neg]

theorem rough_gain (hf : IsLaw f) (hd : ∀ i, 3 * cov f i i ≤ 1) (hij : i ≠ j)
    (hp : 0 < p) (hp' : p < 1) {C : ℝ} (hangle : angle f i j ≤ C * Z f)
    (hz : Z f ≤ 2*p) :
    gain f p i j (reflected f i j) ≤ 8 * (1 + C ^ 2) * p ^ 3 := by
  have hdef := pairDeficit_le hd hij
  unfold pairDeficit at hdef
  have hz0 : 0 ≤ Z f := by linarith [hd i, hd j]
  rw [← dev_sq hf i, ← dev_sq hf j] at hdef
  obtain ⟨hg,hg'⟩ := gamma_bounds hf i j
  have hw := PairEstimates.near_pair_variance (dev_pos hf i).le (dev_pos hf j).le
    (dev_le hf hd i) (dev_le hf hd j) hdef hg hg' hangle
  refine (gain_le hp hp' i j _).trans ?_
  rw [reflected_variance hf]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz 2)
    (show 0 ≤ 1 + C^2 by positivity)
  exact (mul_le_mul_of_nonneg_left (hw.trans hs) (show 0 ≤ 2*p by positivity)).trans_eq
    (by ring)

end PeakProof
end Diagonal
