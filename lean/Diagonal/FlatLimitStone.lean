-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitLinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

/-! Real exponentials of linear forms separate points. On the fixed
compact cube they span a uniformly dense subalgebra. -/

variable {n : ℕ}

abbrev Test (n : ℕ) := C(↥(Q n), ℝ)
noncomputable def expo (L : Lin n) : Test n :=
  ⟨fun x => Real.exp (L x), Real.continuous_exp.comp ((lin_cont L).comp continuous_subtypeVal)⟩

def spanE (n : ℕ) := Submodule.span ℝ (range (@expo n))

lemma mem_exp (L : Lin n) : expo L ∈ spanE n := Submodule.subset_span (mem_range_self L)
lemma mem_one (n) : (1 : Test n) ∈ spanE n := by
  rw [show (1 : Test n) = expo 0 by ext; simp [expo]]
  exact mem_exp _

lemma span_mul {u v : Test n} (hu : u ∈ spanE n) (hv : v ∈ spanE n) :
    u*v ∈ spanE n := by
  unfold spanE at hu hv
  refine Submodule.span_induction₂ (p := fun u v _ _ => u*v ∈ spanE n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
  · rintro _ _ ⟨L,rfl⟩ ⟨K,rfl⟩
    rw [show expo L*expo K = expo (L+K) by ext; simp [expo,Real.exp_add]]
    exact mem_exp _
  · intro x _
    rw [zero_mul]; exact (spanE _).zero_mem
  · intro x _
    rw [mul_zero]; exact (spanE _).zero_mem
  · intro x y z _ _ _ h k
    rw [add_mul]; exact (spanE _).add_mem h k
  · intro x y z _ _ _ h k
    rw [mul_add]; exact (spanE _).add_mem h k
  · intro a x y _ _ h
    rw [smul_mul_assoc]; exact (spanE _).smul_mem a h
  · intro a x y _ _ h
    rw [mul_smul_comm]; exact (spanE _).smul_mem a h

def algebraE (n) : Subalgebra ℝ (Test n) where
  carrier := spanE n
  mul_mem' := span_mul
  one_mem' := mem_one n
  add_mem' := (spanE n).add_mem
  zero_mem' := (spanE n).zero_mem
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (spanE n).smul_mem a (mem_one n)

lemma separate (n) : (algebraE n).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  exact ⟨_,⟨expo (axis i),mem_exp _,rfl⟩,fun h => hi (Real.exp_injective h)⟩

def retract (x : V n) : Q n := ⟨fun i => trunc (x i),fun _ => trunc_mem _⟩
lemma retract_cont : Continuous (@retract n) :=
  Continuous.subtype_mk (continuous_pi fun i => trunc_cont.comp (continuous_apply i)) _
lemma retract_val {x : V n} (hx : x ∈ Q n) : (retract x).val = x :=
  funext fun i => trunc_eq (hx i)

variable {P R : LawOn n}

def ev (P : LawOn n) (u : Test n) := ∫ x, u (retract x) ∂μ P
lemma ev_int (h : Supported P) (u : Test n) :
    Integrable (fun x => u (retract x)) (μ P) :=
  h.int (u.continuous.comp retract_cont)

lemma ev_cont (h : Supported P) : Continuous (ev P) := by
  let _ : CompactSpace ↥(Q n) := isCompact_iff_compactSpace.mp (Q_body n).1
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro u v
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,ev]
  rw [← integral_sub (ev_int h u) (ev_int h v)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (((ev_int h u).sub' (ev_int h v)).abs)
      (integrable_const (dist u v)) ?_).trans_eq (by simp))
  intro x
  simpa only [Real.dist_eq] using (show dist (u (retract x)) (v (retract x)) ≤ dist u v from ContinuousMap.dist_apply_le_dist _)

lemma ev_extend (h : Supported P) {f : V n → ℝ} (hf : Continuous f) :
    ev P ⟨fun x => f x, hf.comp continuous_subtypeVal⟩ = ∫ x, f x ∂μ P := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  exact congrArg f (retract_val hx)

theorem identify (hp : Supported P) (hr : Supported R)
    (he : ∀ L : Lin n, (∫ x, Real.exp (L x) ∂μ P) = ∫ x, Real.exp (L x) ∂μ R) :
    μ P = μ R := by
  let _ : CompactSpace ↥(Q n) := isCompact_iff_compactSpace.mp (Q_body n).1
  have hs : (algebraE n : Set (Test n)) ⊆ {u | ev P u = ev R u} := by
    intro u hu
    change u ∈ Submodule.span ℝ (range (@expo n)) at hu
    refine Submodule.span_induction (p := fun u _ => ev P u = ev R u) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨L,rfl⟩
      exact (ev_extend hp (Real.continuous_exp.comp (lin_cont L))).trans
        ((he L).trans (ev_extend hr (Real.continuous_exp.comp (lin_cont L))).symm)
    · simp [ev]
    · intro u v _ _ hu hv
      simp only [ev,FunLike.coe_add,Pi.add_apply] at hu hv ⊢
      rw [integral_add (ev_int hp _) (ev_int hp _),integral_add (ev_int hr _) (ev_int hr _),hu,hv]
    intro a u _ hu
    simp only [ev,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,integral_const_mul] at hu ⊢
    rw [hu]
  have hall : ∀ u, ev P u = ev R u := by
    intro u
    apply closure_minimal hs (isClosed_eq (ev_cont hp) (ev_cont hr))
    change u ∈ (algebraE n).topologicalClosure
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ (separate n)]
    trivial
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact (ev_extend hp f.continuous).symm.trans ((hall _).trans (ev_extend hr f.continuous))

end Diagonal.FlatLimit
