-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
variable {n : ℕ} {p : ℝ} {K L : Set (V n)}

theorem radius_facts (hp : 0 < p) (hp' : p < 1) :
    0 < radius p ∧ radius p < 1 ∧ 2 * radius p - radius p ^ 2 = p := by
  have h := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have h' := Real.sqrt_pos.mpr (show 0 < 1 - p by linarith)
  unfold radius
  exact ⟨by nlinarith, by linarith, by nlinarith⟩

theorem modelZ_le (hp : 0 < p) (hp' : p < 1) : modelZ p ≤ p := by
  obtain ⟨hr, hr', he⟩ := radius_facts hp hp'
  rw [modelZ, div_le_iff₀ hp]
  have h : 2 * radius p * (1 - radius p) ≤ p := by nlinarith
  have hh : 0 ≤ 2 * radius p * (1 - radius p) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith only [(sq_le_sq₀ hh hp.le).mpr h]

theorem box_eq (n : ℕ) :
    Q n = Set.univ.pi (fun _ => Icc (-1 : ℝ) 1) := by
  ext x
  simp only [Q, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_const, abs_le, mem_Icc]

theorem box_volume (n : ℕ) : volume.real (Q n) = 2 ^ n := by
  rw [box_eq, Measure.real, volume_pi_pi]
  simp [Real.volume_Icc]
  norm_num

theorem box_compact (n : ℕ) : IsCompact (Q n) := by
  rw [box_eq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem slab_body (L : V n →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    SymmetricBody (Q n ∩ {x | |L x| ≤ c}) := by
  have hL := L.continuous_of_finiteDimensional
  have h0 : Q n ∈ 𝓝 (0 : V n) := by
    rw [box_eq]
    exact Filter.mem_of_superset
      ((isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).mem_nhds
        (show (0 : V n) ∈ Set.univ.pi (fun _ => Ioo (-1 : ℝ) 1) by simp [Set.mem_pi]))
      (Set.pi_mono fun _ _ => Ioo_subset_Icc_self)
  refine ⟨⟨(box_compact n).inter_right (isClosed_le hL.abs continuous_const),
    ?_, 0, mem_interior_iff_mem_nhds.mpr (inter_mem h0 ?_)⟩, ?_⟩
  · rw [box_eq, show {x | |L x| ≤ c} = L ⁻¹' Icc (-c) c by ext; simp [abs_le]]
    exact (convex_pi fun _ _ => convex_Icc _ _).inter ((convex_Icc _ _).linear_preimage L)
  · exact (hL.abs.continuousAt.eventually
      (ge_mem_nhds (show |L 0| < c by simpa)))
  · intro x
    simp [Q]

theorem strip_body (hp : 0 < p) (hp' : p < 1) (i j : Fin n) (s : Bool) :
    Body (strip p i j s) := by
  have hr := (radius_facts hp hp').1
  let ev (k : Fin n) : V n →ₗ[ℝ] ℝ := LinearMap.proj k
  cases s
  · simpa [strip, ev] using (slab_body (ev i + -ev j)
      (show 0 < 2 * radius p by positivity)).1
  · simpa [strip, ev] using (slab_body (ev i + ev j)
      (show 0 < 2 * radius p by positivity)).1

theorem body_vol_pos (h : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume h.2.2).ne'
    h.1.measure_lt_top.ne

theorem uniform_int (h : Body K) : Integrable (uniform K) :=
  (integrable_indicator_iff h.1.measurableSet).mpr (integrableOn_const h.1.measure_lt_top.ne)

theorem uniform_mass (h : Body K) : (∫ x, uniform K x) = 1 := by
  rw [uniform, integral_indicator_const _ h.1.measurableSet, smul_eq_mul,
      mul_inv_cancel₀ (body_vol_pos h).ne']

theorem uniform_subset (h : Body K) (hl : IsClosed L)
    (he : uniform K =ᵐ[volume] uniform L) : K ⊆ L := by
  have hi : interior K ⊆ L := by
    intro x hx
    by_contra hx'
    obtain ⟨y, ⟨hy, hy'⟩, hy''⟩ := (Measure.dense_of_ae he).inter_open_nonempty
      (interior K ∩ Lᶜ) (isOpen_interior.inter hl.isOpen_compl) ⟨x, hx, hx'⟩
    have : uniform K y = uniform L y := hy''
    rw [uniform, indicator_of_mem (interior_subset hy), uniform,
        indicator_of_notMem (show y ∉ L from hy')] at this
    exact (inv_ne_zero (body_vol_pos h).ne') this
  have hh := closure_minimal hi hl
  rwa [h.2.1.closure_interior_eq_closure_of_nonempty_interior h.2.2, h.1.isClosed.closure_eq]
    at hh

theorem eq_of_zero_tv (hk : Body K) (hl : Body L)
    (h : tv (uniform K) (uniform L) = 0) : K = L := by
  have h0 : (∫ x, |uniform K x - uniform L x|) = 0 := by unfold tv at h; linarith
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    ((uniform_int hk).sub (uniform_int hl)).abs).mp h0
  have he : uniform K =ᵐ[volume] uniform L := by
    filter_upwards [h1] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  exact Subset.antisymm (uniform_subset hk hl.1.isClosed he)
    (uniform_subset hl hk.1.isClosed he.symm)

abbrev Index (n : ℕ) := {a : Fin n × Fin n × Bool // a.1 ≠ a.2.1}

theorem idx_nonempty (hn : 2 ≤ n) : Nonempty (Index n) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, false), by simp⟩⟩

theorem isStrip_of_zero (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hK : Body K) (he : deltaDist (uniform K) p = 0) : IsStrip K p := by
  have := idx_nonempty hn
  obtain ⟨⟨⟨i,j,s⟩, hij⟩, ha⟩ := exists_eq_ciInf_of_finite
    (f := fun a : Index n => tv (uniform K) (uniform (strip p a.val.1 a.val.2.1 a.val.2.2)))
  exact ⟨i,j,s,hij,eq_of_zero_tv hK (strip_body hp hp' i j s) (ha.trans he)⟩

end StripProof
end Diagonal
