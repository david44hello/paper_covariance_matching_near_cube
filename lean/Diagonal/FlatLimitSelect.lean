-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitFixed
public import Diagonal.MarginalsBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

/-! Coordinates are selected in order. Each new coordinate is inserted
before the remaining selections, so the profiles agree pointwise with the
iterated section integrals, including any support endpoints. -/

structure Select (N k m : ℕ) where
  pick : Fin k → Fin N
  inj : Function.Injective pick
  join : V k × V m → V N
  at_pick : ∀ x y i, join (x,y) (pick i) = x i
  cube_eq : ∀ x y, cube N (join (x,y)) = cube k x * cube m y
  cont : Continuous join
  mp : MeasurePreserving join (volume.prod volume) volume
  bound : ∀ x y, ‖y‖ ≤ ‖join (x,y)‖
  mix : ∀ p q : V k × V m, ∀ a b : ℝ, join (a • p + b • q) = a • join p + b • join q

namespace Select

variable {N k m : ℕ}

def nil (m : ℕ) : Select m 0 m where
  pick := Fin.elim0
  inj := fun i => Fin.elim0 i
  join := Prod.snd
  at_pick := fun _ _ i => Fin.elim0 i
  cube_eq := by
    intro x y
    have hx : x ∈ Q 0 := fun i => Fin.elim0 i
    rw [show cube 0 x = 1 by simp [cube,uniform,hx,cubeVolume],one_mul]
  cont := continuous_snd
  mp := by
    rw [show (volume : Measure (V 0)) = Measure.dirac 0 from Measure.volume_pi_eq_dirac _]
    exact measurePreserving_snd
  bound := fun _ _ => le_rfl
  mix := fun _ _ _ _ => rfl

def cons (i : Fin (N+1)) (S : Select N k m) : Select (N+1) (k+1) m where
  pick := Fin.cons i (fun j => i.succAbove (S.pick j))
  inj := by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases
    · exact fun _ => rfl
    · simp only [Fin.cons_zero,Fin.cons_succ]
      exact fun h => False.elim ((i.succAbove_ne _) h.symm)
    · simp only [Fin.cons_zero,Fin.cons_succ]
      exact fun h => False.elim ((i.succAbove_ne _) h)
    simp only [Fin.cons_succ]
    exact fun h => congrArg Fin.succ (S.inj (Fin.succAbove_right_injective h))
  join := fun p => i.insertNth (p.1 0) (S.join (Fin.tail p.1,p.2))
  at_pick := by
    intro x y l
    cases l using Fin.cases
    · simp
    simp [S.at_pick,Fin.tail]
  cube_eq := by
    intro x y
    rw [cube_split,S.cube_eq]
    have he : cube (k+1) x = line (x 0) * cube k (Fin.tail x) := by
      simpa [Fin.insertNth_zero] using cube_split (0 : Fin (k+1)) (x 0) (Fin.tail x)
    rw [he,mul_assoc]
  cont := by
    have hc : Continuous (fun p : V (k+1) × V m => (Fin.tail p.1,p.2)) :=
      (continuous_pi (fun j => (continuous_apply j.succ).comp continuous_fst)).prodMk continuous_snd
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨(continuous_apply _).comp continuous_fst,fun j =>
      (continuous_apply j).comp (S.cont.comp hc)⟩
  mp := by
    have he := volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (k+1))
    have hp := he.prod (MeasurePreserving.id (volume : Measure (V m)))
    have h₁ := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
    exact h₁.comp (((MeasurePreserving.id (volume : Measure ℝ)).prod S.mp).comp
      (volume_preserving_prodAssoc.comp hp))
  bound := by
    intro x y
    apply (S.bound (Fin.tail x) y).trans
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa only [Fin.insertNth_apply_succAbove] using
      norm_le_pi_norm (i.insertNth (x 0) (S.join (Fin.tail x,y)) : V (N+1)) (i.succAbove j)
  mix := by
    intro p q a b
    have he : (Fin.tail (a • p + b • q).1, (a • p + b • q).2) =
        a • (Fin.tail p.1,p.2) + b • (Fin.tail q.1,q.2) := rfl
    rw [he,S.mix]
    exact Projection.combo i (p.1 0) (q.1 0) _ _ a b

variable (S : Select N k m) {f : Density N}

def profile (f : Density N) (x : V k) := ∫ y, f (S.join (x,y))

lemma cube_join {x : V k} {y : V m} (h : S.join (x,y) ∈ Q N) : y ∈ Q m := by
  have hh : ‖S.join (x,y)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact h i
  exact fun i => (norm_le_pi_norm y i).trans ((S.bound x y).trans hh)

lemma fiber (hf : BoxFunction f) (x : V k) : BoxFunction (fun y => f (S.join (x,y))) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨fun _ => hf.nn _,fun y hy => hf.off _ (fun hx => hy (S.cube_join hx)),
    hf.meas.comp (S.cont.comp (continuous_const.prodMk continuous_id)).measurable,
    ⟨C,fun _ => hC _⟩,?_⟩
  have hm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
      (y z : V m) (hy : 0 < f (S.join (x,y))) (hz : 0 < f (S.join (x,z))) :
      0 < f (S.join (x,a • y + b • z)) ∧
      a*Real.log (f (S.join (x,y)))+b*Real.log (f (S.join (x,z))) ≤
        Real.log (f (S.join (x,a • y+b • z))) := by
    have he : (x,a • y+b • z) = a • (x,y) + b • (x,z) := by
      apply Prod.ext
      · change x = a • x + b • x
        rw [← add_smul,hs,one_smul]
      rfl
    rw [he,S.mix]
    exact hf.chord ha hb hs _ _ hy hz
  exact ⟨fun _ hy _ hz _ _ ha hb hs => (hm ha hb hs _ _ hy hz).1,
    fun _ hy _ hz _ _ ha hb hs => (hm ha hb hs _ _ hy hz).2⟩

lemma off (ho : OnCube f) : OnCube (S.profile f) := by
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards with y
  exact ho _ (fun h => hx (fun i => by simpa only [S.at_pick] using h (S.pick i)))

lemma push {g : V k → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hi : Integrable (fun z => g (fun i => z (S.pick i))*f z)) :
    (∫ z, g (fun i => z (S.pick i))*f z) = ∫ x, g x * S.profile f x := by
  let F := fun z : V N => g (fun i => z (S.pick i))*f z
  have hc : Continuous (fun z : V N => fun i => z (S.pick i)) :=
    continuous_pi (fun _ => continuous_apply _)
  have hm : Measurable F := (hg.comp hc.measurable).mul hf
  have he := integral_map_of_stronglyMeasurable (μ := volume.prod volume)
    S.mp.measurable hm.stronglyMeasurable
  rw [S.mp.map_eq] at he
  refine he.trans ?_
  refine (integral_prod _ (S.mp.integrable_comp_of_integrable hi)).trans ?_
  simp only [Function.comp_apply,S.at_pick,integral_const_mul,profile]

lemma law (hf : IsLaw f) (ho : OnCube f) : IsLaw (S.profile f) := by
  have hb := box_of_law hf ho
  refine ⟨fun _ => integral_nonneg fun _ => hf.nonneg _,?_,
    Marginals.profile_upper hf S.cont S.bound,?_⟩
  · have he := S.push (g := fun _ => 1) measurable_const hf.upper.measurable
      (by simpa using hf.integrable)
    simpa only [one_mul,hf.mass] using he.symm
  have hm {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hs : a+b=1)
      (x y : V k) (hx : 0 < S.profile f x) (hy : 0 < S.profile f y) :
      Real.exp (a*Real.log (S.profile f x)+b*Real.log (S.profile f y)) ≤
        S.profile f (a • x + b • y) := by
    apply pl_box m (S.fiber hb x) (S.fiber hb y) (S.fiber hb _) hx hy ha hb' hs
    intro u v hu hv
    change 0 < f (S.join (a • (x,u) + b • (y,v))) ∧ _ ≤
      Real.log (f (S.join (a • (x,u) + b • (y,v))))
    rw [S.mix]
    exact hb.chord ha hb' hs _ _ hu hv
  have hp {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hs : a+b=1)
      (x y : V k) (hx : 0 < S.profile f x) (hy : 0 < S.profile f y) :
      0 < S.profile f (a • x + b • y) := (Real.exp_pos _).trans_le (hm ha hb' hs x y hx hy)
  exact ⟨fun _ hx _ hy _ _ ha hb' hs => hp ha hb' hs _ _ hx hy,
    fun _ hx _ hy _ _ ha hb' hs => (Real.le_log_iff_exp_le (hp ha hb' hs _ _ hx hy)).mpr
      (hm ha hb' hs _ _ hx hy)⟩

end Select
end Diagonal.FlatLimit
