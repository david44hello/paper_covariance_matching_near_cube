-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftStieltjes
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

/-! Closed dyadic partitions and differentiation with respect to volume.
The two copies of a shared endpoint are harmless even if the curvature
has an atom there. -/
namespace Dyadic

def mesh (a b : ℝ) (d : ℕ) : ℝ := (b-a) / 2^d
def start (a b : ℝ) (d : ℕ) (i : Fin (2^d)) := a + i.val*mesh a b d
def cell (a b : ℝ) (d : ℕ) (i : Fin (2^d)) :=
  Icc (start a b d i) (start a b d i + mesh a b d)

variable {a b : ℝ}

theorem mesh_pos (h : a < b) (d : ℕ) : 0 < mesh a b d :=
  div_pos (sub_pos.mpr h) (by positivity)

theorem mesh_eq (a b : ℝ) (d : ℕ) : ((2^d:ℕ):ℝ)*mesh a b d = b-a := by
  simp only [mesh,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_cancel₀ _ (by positivity)

theorem mesh_limit (h : a < b) :
    Tendsto (fun d => mesh a b d / 2) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun d => div_pos (mesh_pos h d) (by norm_num)⟩
  have hh : Tendsto (mesh a b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  simpa using hh.div_const 2

theorem sub (h : a < b) (d : ℕ) (i : Fin (2^d)) : cell a b d i ⊆ Icc a b := by
  have h0 := mesh_pos h d
  have hi : (i.val:ℝ)+1 ≤ ((2^d:ℕ):ℝ) := by exact_mod_cast i.isLt
  apply Icc_subset_Icc
  · unfold start
    exact le_add_of_nonneg_right (by positivity)
  unfold start
  linarith only [mesh_eq a b d,mul_le_mul_of_nonneg_right hi h0.le]

theorem width (h : a < b) (d : ℕ) (i : Fin (2^d)) :
    (volume.restrict (Icc a b)).real (cell a b d i) = mesh a b d := by
  rw [Measure.real,Measure.restrict_apply (show MeasurableSet (cell a b d i) from measurableSet_Icc),
    inter_eq_self_of_subset_left (sub h d i)]
  change volume.real (cell a b d i) = mesh a b d
  unfold cell
  rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right (mesh_pos h d).le)]
  ring

theorem separated (h : a < b) (d : ℕ) {i j : Fin (2^d)} (hij : i < j) :
    start a b d i + mesh a b d ≤ start a b d j := by
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  unfold start
  linarith only [mul_le_mul_of_nonneg_right hh (mesh_pos h d).le]

theorem partition (h : a < b) (d : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc a b), ∃! i, x ∈ cell a b d i := by
  have hz : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, x ≠ start a b d i :=
    ae_all_iff.mpr fun _ => volume.ae_ne _
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (volume.ae_ne b),
    ae_restrict_of_ae hz] with x hx hxb hn
  have h0 := mesh_pos h d
  let y := (x-a)/mesh a b d
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) h0.le
  have h1 : y < ((2^d:ℕ):ℝ) := by
    unfold y
    rw [div_lt_iff₀ h0,mesh_eq]
    linarith [lt_of_le_of_ne hx.2 hxb]
  let i : Fin (2^d) := ⟨⌊y⌋₊,Nat.floor_lt hy |>.mpr h1⟩
  have hi : x ∈ cell a b d i := by
    change a+↑⌊y⌋₊*mesh a b d ≤ x ∧ x ≤ a+↑⌊y⌋₊*mesh a b d + mesh a b d
    have h2 := (le_div_iff₀ h0).mp (Nat.floor_le hy)
    have h3 := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one y)
    constructor <;> linarith only [h2,h3]
  refine ⟨i,hi,?_⟩
  intro j hj
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hn j (le_antisymm (hi.2.trans (separated h d hij)) hj.1)).elim
  · exact hij.symm
  exact (hn i (le_antisymm (hj.2.trans (separated h d hij)) hi.1)).elim

theorem overlap (h : a < b) (d : ℕ) (x : ℝ) :
    stair (cell a b d) (fun _ => 1) x ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun i => x ∈ cell a b d i)
  have he : stair (cell a b d) (fun _ => 1) x = S.card := by
    simp [stair,indicator,S]
  rw [he]
  suffices S.card ≤ 2 by exact_mod_cast this
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  let i := S.min' hs
  have hi : x ∈ cell a b d i := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hsub : S.image Fin.val ⊆ {i.val,i.val+1} := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    have hj' : x ∈ cell a b d j := (Finset.mem_filter.mp hj).2
    have h1 : i.val ≤ j.val := S.min'_le _ hj
    have h2 : j.val ≤ i.val+1 := by
      by_contra! hn
      have hh : (i.val:ℝ)+1 < j.val := by exact_mod_cast hn
      have ht := hj'.1.trans hi.2
      unfold start at ht
      linarith only [ht,mul_lt_mul_of_pos_right hh (mesh_pos h d)]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hh
  exact hh.trans (by simp)

theorem as_ball (a b : ℝ) (d : ℕ) (i : Fin (2^d)) :
    cell a b d i = Metric.closedBall (start a b d i + mesh a b d / 2) (mesh a b d / 2) := by
  rw [Real.closedBall_eq_Icc,cell]
  congr 1 <;> ring


theorem differentiate (h : a < b) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun d => stair (cell a b d)
        (fun i => ν.real (cell a b d i) / (volume.restrict (Icc a b)).real (cell a b d i)) x)
        atTop (𝓝 ((ν.rnDeriv volume x).toReal)) := by
  have hp := ae_all_iff.mpr (partition h)
  have hν := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_rnDeriv ν
  filter_upwards [hp,ae_restrict_of_ae hν,ae_restrict_of_ae (ν.rnDeriv_lt_top volume)]
    with x hx hx' hx''
  choose j hj hu using hx
  have hm : Tendsto (fun d => cell a b d (j d)) atTop
      ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).filterAt x) := by
    simp_rw [as_ball]
    apply IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt _ _ _ (mesh_limit h)
    filter_upwards with d
    rw [one_mul,← as_ball]
    exact hj d
  refine ((ENNReal.tendsto_toReal hx''.ne).comp (hx'.comp hm)).congr' ?_
  filter_upwards with d
  simp only [Function.comp_apply]
  rw [stair_at (hj d) (hu d),ENNReal.toReal_div,Measure.real,Measure.real,
    Measure.restrict_apply (show MeasurableSet (cell a b d (j d)) from measurableSet_Icc),inter_eq_self_of_subset_left (sub h _ _)]

end Dyadic
end Diagonal.Paths.Lifting
