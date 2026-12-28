-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

def rad (α : V n) (j : ℕ) (i : Fin n) : ℝ := 1 + j * α i
def band (α : V n) (j : ℕ) (i : Fin n) : Set ℝ :=
  Icc (-rad α (j+1) i) (rad α (j+1) i) \ Icc (-rad α j i) (rad α j i)
def side (α : V (n+1)) (j : ℕ) (i : Fin (n+1)) (k : Fin n) :=
  if i.succAbove k < i then rad α j (i.succAbove k) else rad α (j+1) (i.succAbove k)

variable {α : V n} {K : Set (V n)}

theorem rad_mono (ha : ∀ i, 0 ≤ α i) (j : ℕ) (i : Fin n) :
    rad α j i ≤ rad α (j+1) i := by
  unfold rad
  push_cast
  linarith [ha i]

theorem band_meas (α : V n) (j : ℕ) (i : Fin n) : MeasurableSet (band α j i) :=
  measurableSet_Icc.diff measurableSet_Icc

theorem mem_band {t : ℝ} {j : ℕ} {i : Fin n} :
    t ∈ band α j i ↔ |t| ≤ rad α (j+1) i ∧ rad α j i < |t| := by
  simp [band, ← abs_le]

theorem band_volume (ha : ∀ i, 0 ≤ α i) (j : ℕ) (i : Fin n) :
    volume.real (band α j i) = 2 * α i := by
  have h := rad_mono ha j i
  have h1 : 0 ≤ rad α j i := by unfold rad; have := ha i; positivity
  rw [band, measureReal_sdiff (μ := volume) (Icc_subset_Icc (neg_le_neg h) h) measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  unfold rad
  push_cast
  ring

def piece (K : Set (V n)) (α : V n) (j : ℕ) (i : Fin n) : Set (V n) :=
  shell K α j ∩ {x | rad α j i < |x i| ∧ ∀ k < i, |x k| ≤ rad α j k}

theorem box_meas (α : V n) (j : ℕ) : MeasurableSet (outerBox α j) := by
  unfold outerBox
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem shell_meas (hK : Body K) (α : V n) (j : ℕ) : MeasurableSet (shell K α j) :=
  (hK.1.measurableSet.diff (box_meas _ _)).inter (box_meas _ _)

theorem piece_meas (hK : Body K) (α : V n) (j : ℕ) (i : Fin n) :
    MeasurableSet (piece K α j i) := by
  have hm : MeasurableSet {x : V n | ∀ k < i, |x k| ≤ rad α j k} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
  exact (shell_meas hK α j).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply i).abs).inter hm)

theorem first_piece {x : V n} {j : ℕ} (hx : x ∈ shell K α j) :
    ∃! i, x ∈ piece K α j i := by
  classical
  let s := Finset.univ.filter (fun i => rad α j i < |x i|)
  have hs : s.Nonempty := by
    have h := hx.1.2
    simp only [outerBox,mem_ofPred_eq,not_forall,not_le] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let i := s.min' hs
  have hi := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have minimal : ∀ k, rad α j k < |x k| → i ≤ k :=
    fun k hk => s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩)
  refine ⟨i,⟨hx,hi,fun k hk => le_of_not_gt fun h => (not_le.mpr hk) (minimal k h)⟩,?_⟩
  intro k hk
  exact le_antisymm (le_of_not_gt fun h => hi.not_ge (hk.2.2 i h)) (minimal k hk.2.1)

theorem avg_pieces (hK : Body K) (α : V n) (j : ℕ) {F : Density n} (hf : Continuous F) :
    avg (shell K α j) F = ∑ i, avg (piece K α j i) F := by
  have hi (i) : IntegrableOn F (piece K α j i) :=
    (hf.continuousOn.integrableOn_compact hK.1).mono_set (fun _ h => h.1.1.1)
  have he : (shell K α j).indicator F = fun x => ∑ i, (piece K α j i).indicator F x := by
    ext x
    by_cases hx : x ∈ shell K α j
    · obtain ⟨i,hi,hu⟩ := first_piece hx
      rw [indicator_of_mem hx, Finset.sum_eq_single i, indicator_of_mem hi]
      · exact fun k _ hk => indicator_of_notMem (fun h => hk (hu k h)) _
      simp
    rw [indicator_of_notMem hx]
    exact (Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun h : x ∈ piece K α j i => hx h.1) _).symm
  unfold avg
  rw [← integral_indicator (shell_meas hK α j),he,
    integral_finsetSum _ (fun i _ => (hi i).integrable_indicator (piece_meas hK α j i)),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_indicator (piece_meas hK α j i)]

section Axis
variable {α : V (n+1)} {K : Set (V (n+1))}

theorem side_bounds (ha : ∀ i, 0 ≤ α i) (j : ℕ) (i : Fin (n+1)) (k : Fin n) :
    1 ≤ side α j i k ∧ side α j i k ≤ 1 + (1+(j:ℝ))*α (i.succAbove k) := by
  have h0 := ha (i.succAbove k)
  have h := rad_mono ha j (i.succAbove k)
  unfold side rad
  push_cast
  split <;> constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem rad_upper (ha : ∀ i, 0 ≤ α i) (hs : (∑ i, α i) ≤ 1)
    (j : ℕ) (i : Fin (n+1)) : rad α (j+1) i ≤ 2 * (1+(j:ℝ)) := by
  have hi := (Finset.single_le_sum (f := α) (fun k _ => ha k) (Finset.mem_univ i)).trans hs
  unfold rad
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem side_sizes (ha : ∀ i, 0 ≤ α i) (hs : (∑ i, α i) ≤ 1)
    (j : ℕ) (i : Fin (n+1)) : Sizes (side α j i) (2 * (1+(j:ℝ))) := by
  have ht : 1 ≤ 1+(j:ℝ) := by simp
  have hh (k) : side α j i k ≤ 2*(1+(j:ℝ)) := by
    have hu := rad_upper ha hs j (i.succAbove k)
    unfold side
    split
    · exact (rad_mono ha _ _).trans hu
    exact hu
  refine ⟨by linarith,fun k => (side_bounds ha j i k).1,hh,?_⟩
  let d := 1+(j:ℝ)
  have hl (k) : side α j i k ^ 2 - 1 ≤ (2*d)^2 * α (i.succAbove k) := by
    obtain ⟨h1,h2⟩ := side_bounds ha j i k
    have h3 : side α j i k + 1 ≤ 4*d := by unfold d; linarith [hh k]
    have hu := mul_le_mul (show side α j i k - 1 ≤ d * α (i.succAbove k) by
      unfold d; linarith) h3 (by linarith)
      (mul_nonneg (by unfold d; positivity) (ha _))
    linarith only [hu]
  refine (Finset.sum_le_sum (fun k _ => hl k)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) ((skip_le i α ha).trans hs)

theorem side_vol (ha : ∀ i, 0 ≤ α i) (j : ℕ) (i : Fin (n+1)) :
    (∏ k, side α j i k) ≤ Real.exp ((1+(j:ℝ)) * ∑ i, α i) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (skip_le i α ha) (by positivity : 0 ≤ 1+(j:ℝ))))
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ => zero_le_one.trans (side_bounds ha j i k).1)
    fun k _ => (side_bounds ha j i k).2.trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem mem_piece (ha : ∀ i, 0 ≤ α i) (j : ℕ) (i : Fin (n+1)) (t : ℝ) (y : V n) :
    insert i t y ∈ piece K α j i ↔ t ∈ band α j i ∧
      insert i t y ∈ K ∧ ∀ k, |y k| ≤ side α j i k := by
  have he : insert i t y i = t := Fin.insertNth_apply_same _ _ _
  have hk (k) : insert i t y (i.succAbove k) = y k := Fin.insertNth_apply_succAbove _ _ _ _
  rw [mem_band]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,hout⟩,hlo,hp⟩
    refine ⟨⟨he ▸ hout i,he ▸ hlo⟩,hx,fun k => ?_⟩
    rw [← hk]
    unfold side
    split
    · exact hp _ (by assumption)
    exact hout _
  rintro ⟨⟨hhi,hlo⟩,hx,hs⟩
  refine ⟨⟨⟨hx,fun h => hlo.not_ge (he ▸ h i)⟩,?_⟩,by rwa [he],?_⟩
  · change ∀ k, |insert i t y k| ≤ rad α (j+1) k
    rw [i.forall_iff_succAbove]
    refine ⟨by rwa [he],fun k => ?_⟩
    rw [hk]
    refine (hs k).trans ?_
    unfold side
    split
    · exact rad_mono ha j _
    exact le_rfl
  intro k hki
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hki.ne
  rw [hk]
  simpa [side,hki] using hs l
end Axis

end Diagonal.Match.Shells
