-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.QuadraticMGFScalar
public import Diagonal.MatchSections

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Diagonal.Match.QuadraticMGF

variable {n : ℕ}

/-- Jensen's inequality under the cube average for a finite mixture. -/
theorem mixture {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → Density n) (g : Density n)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, Continuous (p i)) (hg : Continuous g)
    (he : ∀ x, g x = ∑ i, w i * p i x)
    (hi : ∀ i, (∫ x, Real.exp (p i x) * cube n x) ≤ 2) :
    (∫ x, Real.exp (g x) * cube n x) ≤ 2 := by
  let f := fun i (x : V n) => w i * (Real.exp (p i x) * cube n x)
  have hf (i) : Integrable (f i) := (cube_product_int (hp i).rexp).const_mul _
  refine (integral_mono (cube_product_int hg.rexp)
    (integrable_finsetSum Finset.univ fun i _ => hf i) ?_).trans ?_
  · intro x
    have h := convexOn_exp.map_sum_le (t := Finset.univ) (p := fun i => p i x)
      (fun i _ => hw i) hs (fun i _ => mem_univ _)
    simp only [smul_eq_mul, ← he] at h
    simpa only [f, Finset.sum_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right h ((cube_isLaw n).nonneg x)
  · rw [integral_finsetSum _ fun i _ => hf i]
    calc
      _ ≤ ∑ i, w i * 2 := by
        apply Finset.sum_le_sum
        intro i _
        unfold f
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hi i) (hw i)
      _ = 2 := by rw [← Finset.sum_mul, hs, one_mul]

/-- Normalize a row against a possibly larger squared norm. A zero
denominator forces the row to vanish, so it causes no exceptional term. -/
theorem normalize (b : V n) (w : ℝ) (hb : ∑ j, b j ^ 2 ≤ w) :
    ∃ v : V n, (∑ j, v j ^ 2) ≤ 1 ∧ ∀ x, lin b x ^ 2 = w * lin v x ^ 2 := by
  have hw : 0 ≤ w := le_trans (by positivity) hb
  rcases hw.eq_or_lt with hw0|hw0
  · have hz : b = 0 := by
      ext j
      have hj := (Finset.single_le_sum (s := Finset.univ) (f := fun j => b j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans hb
      change b j = 0
      nlinarith
    exact ⟨0, by simp, by simp [hz, lin]⟩
  let r := Real.sqrt w
  have hr2 : r^2 = w := Real.sq_sqrt hw
  refine ⟨fun j => b j / r, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, hr2]
    exact (div_le_one hw0).mpr hb
  · intro x
    simp only [lin, div_mul_eq_mul_div, ← Finset.sum_div, div_pow, hr2,
      mul_div_cancel₀ _ hw0.ne']

def energy (B : Mat n) (x : V n) := (∑ i, lin (B i) x ^ 2) / 8

theorem energy_cont (B : Mat n) : Continuous (energy B) :=
  (continuous_finsetSum _ fun i _ => (lin_cont (B i)).pow 2).div_const _

/-- Weight each normalized cut row by the squared norm of its original
uncut row. The weights sum to one even when the cut is empty. -/
theorem energy_mgf {A : Mat n} (ha : frob A = 1) (s : Fin n → Bool) :
    (∫ x, Real.exp (energy (cut s A) x) * cube n x) ≤ 2 := by
  let w := fun i => ∑ j, A i j ^ 2
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hs : ∑ i, w i = 1 := by unfold w; rw [← frob_sq, ha, one_pow]
  have hb (i) : ∑ j, cut s A i j ^ 2 ≤ w i := by
    apply Finset.sum_le_sum
    intro j _
    simp only [cut, Matrix.of_apply]
    split
    · exact le_rfl
    · simpa using sq_nonneg (A i j)
  choose v hv he using fun i => normalize (cut s A i) (w i) (hb i)
  refine mixture w (fun i x => lin (v i) x ^ 2 / 8) _ hw hs
    (fun i => ((lin_cont _).pow 2).div_const _) (energy_cont _) ?_
    (fun i => linear_square (hv i))
  intro x
  simp only [energy, he, Finset.sum_div, mul_div_assoc]

/-- Bilinear form evaluated with the same coordinates in both slots. -/
def cross (B : Mat n) (x : V n) := lin (vector B x) x

theorem cross_cont (B : Mat n) : Continuous (cross B) := by
  unfold cross vector lin
  exact continuous_finsetSum _ fun i _ => by fun_prop

theorem vector_mix (s : Fin n → Bool) (A : Mat n) (x y : V n) :
    vector (cut s A) (mix s x y) = vector (cut s A) x := by
  ext i
  unfold vector lin
  apply Finset.sum_congr rfl
  intro j _
  cases h : s j <;> simp [cut, mix, h]

theorem cross_mix (s : Fin n → Bool) (A : Mat n) (x y : V n) :
    cross (cut s A) (mix s x y) = lin (vector (cut s A) x) y := by
  rw [cross, vector_mix]
  unfold lin
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [vector, lin, cut, mix, h]

theorem energy_mix (s : Fin n → Bool) (A : Mat n) (x y : V n) :
    energy (cut s A) (mix s x y) = energy (cut s A) x := by
  let B := cut s A
  change (∑ i, vector B (mix s x y) i ^ 2) / 8 = (∑ i, vector B x i ^ 2) / 8
  unfold B
  rw [vector_mix]

theorem section_mgf (B : Mat n) (x : V n) :
    (∫ y in Q n, Real.exp (lin (vector B x) y / 2)) ≤
      ∫ _y in Q n, Real.exp (energy B x) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^n)⁻¹)
  rw [← cube_avg, setIntegral_const, smul_eq_mul, volume_Q,
    mul_comm ((2:ℝ)^n), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  let v := vector B x
  have h1 (y : V n) : lin (vector B x) y / 2 = Linear.dot ((1/2:ℝ) • v) y := by
    rw [Linear.dot_comm, Linear.dot_smul, Linear.dot_comm]
    change lin v y / 2 = 1 / 2 * lin v y
    ring
  simp_rw [h1]
  refine (Linear.mgf_bounds _).2.trans_eq ?_
  rw [Linear.dot_smul, Linear.dot_comm, Linear.dot_smul]
  have h2 : Linear.dot v v = ∑ i, lin (B i) x ^ 2 := by simp [v, vector, Linear.dot, sq]
  rw [h2, energy]
  congr 1
  ring

/-- Given the columns, resample the rows independently by the cube swap.
The coefficient vector of the linear form depends only on the columns. -/
theorem cut_mgf {A : Mat n} (ha : frob A = 1) (s : Fin n → Bool) :
    (∫ x, Real.exp (cross (cut s A) x / 2) * cube n x) ≤ 2 := by
  let B := cut s A
  let g := fun x => Real.exp (energy B x) - Real.exp (cross B x / 2)
  have hc := (energy_cont B).rexp
  have hd := ((cross_cont B).div_const 2).rexp
  have hsec (x : V n) : 0 ≤ ∫ y in Q n \ (mix s x ⁻¹' ∅), g (mix s x y) := by
    simp only [preimage_empty, sdiff_empty, g, B, cross_mix, energy_mix]
    rw [integral_sub (integrableOn_const (Q_body _).1.measure_lt_top.ne)
      (((lin_cont _).div_const 2).rexp.continuousOn.integrableOn_compact (Q_body _).1)]
    exact sub_nonneg.mpr (section_mgf B x)
  have h := by_sections isClosed_empty s (g := g) (hc.sub hd) hsec
  rw [sdiff_empty] at h
  unfold g at h
  rw [integral_sub (hc.continuousOn.integrableOn_compact (Q_body _).1)
    (hd.continuousOn.integrableOn_compact (Q_body _).1), sub_nonneg] at h
  refine le_trans ?_ (energy_mgf ha s)
  rw [cube_avg, cube_avg]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Diagonal.Match.QuadraticMGF
