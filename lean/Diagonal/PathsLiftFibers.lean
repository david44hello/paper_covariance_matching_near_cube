-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftLaw
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

def join (n k : ℕ) : (V n × V k) ≃ᵐ Space n k :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ)).symm

theorem split {F : Space n k → ℝ} (h : Integrable F) :
    (∫ z, F z) = ∫ x : V n, ∫ y : V k, F (join n k (x,y)) := by
  have hp : MeasurePreserving (join n k) :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  rw [← hp.integral_comp']
  exact integral_prod _ (hp.integrable_comp_of_integrable h)

@[simp] theorem left_join (x : V n) (y : V k) : left (join n k (x,y)) = x := rfl
@[simp] theorem right_join (x : V n) (y : V k) : right (join n k (x,y)) = y := rfl

variable (P : Potential f) (i : Fin (n+1))

def base (k : ℕ) (t : ℝ) (x : V n) :=
  0 < f (i.insertNth t x) ∧ P.W (i.insertNth t x) ≤ k

def ind (k : ℕ) (t : ℝ) : Space n k → ℝ := (body P i k t).indicator (fun _ => 1)

theorem join_mem (hk : 0 < k) (t : ℝ) (x : V n) (y : V k) :
    join n k (x,y) ∈ body P i k t ↔
      base P i k t x ∧ y ∈ Diagonal.Box.box k (rad P i k t x) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  simp only [body,base,filled,mem_ofPred_eq,left_join,right_join,Diagonal.Box.box]
  have hh (h : 0 < f (i.insertNth t x)) (hw : P.W (i.insertNth t x) ≤ k) (j : Fin k) :
      |y j| ≤ rad P i k t x ↔ P.W (i.insertNth t x) + k*|y j| ≤ k := by
    have he : 0 ≤ 1-P.W (i.insertNth t x)/k :=
      sub_nonneg.mpr ((div_le_iff₀ hk').mpr (by simpa))
    rw [rad,Match.Potential.height,ite_eq_left h,max_eq_right he,le_sub_comm,div_le_iff₀ hk']
    constructor <;> intro <;> linarith
  constructor
  · rintro ⟨h,h'⟩
    have hw : P.W (i.insertNth t x) ≤ k :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ (k:ℝ)*|y ⟨0,hk⟩|)).trans (h' ⟨0,hk⟩)
    exact ⟨⟨h,hw⟩,fun j => (hh h hw j).mpr (h' j)⟩
  rintro ⟨⟨h,hw⟩,hy⟩
  exact ⟨h,fun j => (hh h hw j).mp (hy j)⟩

theorem ind_eq (hk : 0 < k) {t : ℝ} {x : V n} (hx : base P i k t x) (y : V k) :
    ind P i k t (join n k (x,y)) =
      (Diagonal.Box.box k (rad P i k t x)).indicator (fun _ => (1:ℝ)) y := by
  by_cases hy : y ∈ Diagonal.Box.box k (rad P i k t x) <;> simp [ind,join_mem P i hk,hx,hy]

theorem ind_zero (hk : 0 < k) {t : ℝ} {x : V n} (hx : ¬ base P i k t x) (y : V k) :
    ind P i k t (join n k (x,y)) = 0 := by simp [ind,indicator,join_mem P i hk,hx]

theorem fiber_mass (hk : 0 < k) (t : ℝ) (x : V n) :
    (∫ y : V k, ind P i k t (join n k (x,y))) = 2^k*density P i k t x := by
  by_cases hx : base P i k t x
  · simp_rw [ind_eq P i hk hx]
    rw [Diagonal.Box.box_mass,max_eq_left (rad_nn _ _ _ _ _),mul_one,mul_pow]
    rfl
  have he : rad P i k t x = 0 := by
    unfold rad Match.Potential.height
    split
    next h =>
      have hw := le_of_not_ge (fun hw => hx ⟨h,hw⟩)
      exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (by positivity : (0:ℝ)<k)).mpr
        (by simpa)))
    rfl
  simp [ind_zero P i hk hx,density,he,hk.ne']

theorem skin_int (ho : OnCube f) (hk : 0 < k) (t : ℝ) {F : Space n k → ℝ}
    (hc : Continuous F) : Integrable (fun z => F z * ind P i k t z) := by
  have hm := (compact P i ho hk t)
  have he : (fun z => F z * ind P i k t z) = (body P i k t).indicator F := by
    ext z
    by_cases hz : z ∈ body P i k t <;> simp [ind,hz]
  rw [he]
  exact (hc.continuousOn.integrableOn_compact hm).integrable_indicator hm.measurableSet

theorem volume_eq (ho : OnCube f) (hk : 0 < k) (t : ℝ) :
    volume.real (body P i k t) = 2^k*mass P i k t := by
  have h : Integrable (ind P i k t) := by
    simpa using skin_int P i ho hk t (F := fun _ => 1) continuous_const
  have he := split h
  simp_rw [fiber_mass P i hk t] at he
  rw [integral_const_mul] at he
  unfold ind at he
  rw [integral_indicator (closed P i hk t).measurableSet,setIntegral_const,smul_eq_mul,
    mul_one] at he
  exact he

theorem full (ho : OnCube f) (hk : 0 < k) {t : ℝ} (ht : 0 < mass P i k t) :
    (interior (body P i k t)).Nonempty := by
  have hp : 0 < volume.real (body P i k t) := by rw [volume_eq P i ho hk]; positivity
  exact ((convex P i k t).addHaar_pos_iff_interior_nonempty (μ := volume)).mp
    (ENNReal.toReal_pos_iff.mp hp).1

theorem body_law (ho : OnCube f) (hk : 0 < k) {t : ℝ} (ht : 0 < mass P i k t) :
    ∃ A, UniformOn (body P i k t) A := by
  apply uniform_exists (closed P i hk t).measurableSet _
    (fun x hx => inside P i ho hk hx)
  rw [volume_eq P i ho hk]
  positivity

theorem eval_uniform (ho : OnCube f) (hk : 0 < k) {t : ℝ} {A : Law (Fin n ⊕ Fin k)}
    (ha : UniformOn (body P i k t) A) {F : Space n k → ℝ} (hc : Continuous F) :
    expect A (fun z => F (coords z)) =
      (∫ x : V n, ∫ y : V k, F (join n k (x,y)) * ind P i k t (join n k (x,y))) /
        (2^k*mass P i k t) := by
  rw [ha F hc,volume_eq P i ho hk,← split (skin_int P i ho hk t hc)]
  congr 1
  rw [← integral_indicator (closed P i hk t).measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ body P i k t <;> simp [ind,hx])

theorem horizontal_eval (ho : OnCube f) (hk : 0 < k) {t : ℝ} {A : Law (Fin n ⊕ Fin k)}
    (ha : UniformOn (body P i k t) A) {F : Transport.Box (Fin n) → ℝ} (hc : Continuous F) :
    expect (horizontalLaw A) F =
      (∫ x, F (clip x) * density P i k t x) / mass P i k t := by
  have hg : Continuous (fun x : Space n k => F (clip (left x))) := hc.comp (cont_clip.comp cont_left)
  have he : ∀ z : Transport.Box (Fin n ⊕ Fin k), clip (left (coords z)) = horizontal z :=
    fun z => clip_eq (horizontal z)
  have hh := eval_uniform P i ho hk ha hg
  simp only [he,left_join,integral_const_mul,fiber_mass P i hk t,
    mul_left_comm (F (clip _)) ((2 : ℝ)^k)] at hh
  rw [horizontal_expect _ _ hc,hh]
  exact mul_div_mul_left _ _ (by positivity)

end Diagonal.Paths.Lifting
