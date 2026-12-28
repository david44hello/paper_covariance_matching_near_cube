-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsMarginal
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

open CompactTests.FromPaths

variable {ρ : ℝ} {F : Density (n+2)} {i : Fin (n+2)} {j : Fin (n+1)}

def pairWindow : Set ℝ := Ioo (-(15/16)) (15/16)
def truncate (x : ℝ) := max (-(7/8)) (min x (7/8))

theorem truncate_cont : Continuous truncate := by unfold truncate; fun_prop

theorem truncate_eq {x : ℝ} (hx : x ∈ CompactTests.outer) : truncate x = x := by
  rw [truncate,min_eq_left hx.2,max_eq_right hx.1]

theorem truncate_mem (x : ℝ) : truncate x ∈ pairWindow := by
  have hx : -(7/8) ≤ truncate x := le_max_left _ _
  have hy : truncate x ≤ 7/8 := max_le (by norm_num) (min_le_right _ _)
  exact ⟨by linarith,by linarith⟩

def logPair (f : Density (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) (x y : ℝ) :=
  -(Real.log 4 + Real.log (pair f i j (truncate x) (truncate y)))

theorem log_cont (hf : IsLaw F) (ho : OnCube F)
    (hp : ∀ x ∈ pairWindow, ∀ y ∈ pairWindow, 0 < pair F i j x y) :
    CompactTests.Joint (logPair F i j) := by
  let G := fun z : ℝ × ℝ => Real.log (pair F i j z.1 z.2)
  let S := pairWindow ×ˢ pairWindow
  have hc : ConcaveOn ℝ S G := by
    refine ⟨(convex_Ioo _ _).prod (convex_Ioo _ _),?_⟩
    intro x hx y hy a b ha hb hab
    exact (pair_chord hf ho ha hb hab (hp _ hx.1 _ hx.2) (hp _ hy.1 _ hy.2)).2
  have h1 := hc.continuousOn_interior
  have hop : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  rw [hop.interior_eq] at h1
  let t := fun z : ℝ × ℝ => (truncate z.1,truncate z.2)
  have ht : Continuous t := (truncate_cont.comp continuous_fst).prodMk
    (truncate_cont.comp continuous_snd)
  have h2 : Continuous (G ∘ t) := h1.comp_continuous ht
    (fun z => ⟨truncate_mem _,truncate_mem _⟩)
  exact (continuous_const.add h2).neg

theorem log_size {x : ℝ} (h1 : 1/5 ≤ x) (h2 : x ≤ 1/3) :
    |-(Real.log 4 + Real.log x)| ≤ 1 := by
  have hx : 0 < x := by linarith
  rw [abs_neg,← Real.log_mul (by norm_num) hx.ne',abs_le]
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (4*x)⁻¹)
  rw [Real.log_inv] at he
  have hv : (4*x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  constructor
  · linarith
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4*x)]

theorem flat_box (hf : IsLaw F) (ho : OnCube F) (hb : 4 ≤ B) (hz : z B F ≤ threshold)
    (hd : ∀ᵐ t, |t| ≤ 1 → Dom2 (sectionAt F i t) ((1+precision)/2)) :
    FlatBox F i j (logPair F i j) := by
  have h (x) (hx : |x| < 15/16) := slice_dom (j := j) hf ho hb hz hd hx
  have hp (x) (hx : x ∈ pairWindow) (y) (hy : y ∈ pairWindow) : 0 < pair F i j x y :=
    lt_of_lt_of_le (by norm_num) ((h x (abs_lt.mpr hx)).2.1 y (abs_lt.mpr hy).le).1
  refine ⟨log_cont hf ho hp,?_,fun x hx => (h x (by linarith)).1,
    fun x hx => (h x (by linarith)).2.2.1,fun x hx => (h x (by linarith)).2.2.2⟩
  intro x hx y hy
  have hx' : |x| < 15/16 := lt_of_le_of_lt (CompactTests.in_box.mp hx) (by norm_num)
  have hy' : |y| < 15/16 := lt_of_le_of_lt (CompactTests.in_box.mp hy) (by norm_num)
  have hm := (h _ hx').2.1 y hy'.le
  simp only [CompactTests.density,logPair,truncate_eq hx,truncate_eq hy,neg_neg,
    Real.exp_add,Real.exp_log (hp x (abs_lt.mp hx') y (abs_lt.mp hy')),
    Real.exp_log (by norm_num : (0:ℝ) < 4)]
  exact ⟨by ring,log_size hm.1 hm.2⟩

theorem pair_swap (F : Density (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) (x y : ℝ) :
    pair F i j x y = pair F (i.succAbove j) (j.predAbove i) y x := by
  have he (z : V n) :
      (i.insertNth x (j.insertNth y z) : V (n+2)) =
      (i.succAbove j).insertNth y ((j.predAbove i).insertNth x z) := by
    ext k
    revert k
    rw [i.forall_iff_succAbove,j.forall_iff_succAbove]
    constructor
    · have h := Fin.succAbove_succAbove_predAbove i j
      refine Eq.trans ?_ (congrArg ((i.succAbove j).insertNth y
        ((j.predAbove i).insertNth x z) : V (n+2)) h)
      simp
    constructor
    · simp
    intro k
    have h := Fin.succAbove_succAbove_succAbove_predAbove i j k
    refine Eq.trans ?_ (congrArg ((i.succAbove j).insertNth y
      ((j.predAbove i).insertNth x z) : V (n+2)) h)
    simp
  exact integral_congr_ae (.of_forall fun z => congrArg F (he z))

def logs (F : Density (n+2)) (i : Fin (n+2)) : Fin (n+2) → ℝ → ℝ → ℝ :=
  i.insertNth (fun _ _ => 0) (fun j => logPair F i j)

theorem logs_eq (F : Density (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) :
    logs F i (i.succAbove j) = logPair F i j := Fin.insertNth_apply_succAbove _ _ _ _

theorem logs_transpose (F : Density (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) :
    logs F (i.succAbove j) i = fun x y => logs F i (i.succAbove j) y x := by
  have h := congrArg (logs F (i.succAbove j)) (Fin.succAbove_succAbove_predAbove i j)
  rw [logs_eq] at h
  rw [← h,logs_eq]
  ext x y
  unfold logPair
  rw [pair_swap F i j]

theorem box_flatness (hb : 4 ≤ B) (hp : FlatProjections B ρ) : BoxFlatness B ρ := by
  obtain ⟨s,hs,h⟩ := hp precision prec_pos
  refine ⟨min s threshold,lt_min hs thresh_pos,?_⟩
  intro m f hf ho hρ hz
  refine ⟨logs f,?_⟩
  intro i j
  refine ⟨logs_transpose _ _ _,?_⟩
  rw [logs_eq]
  apply flat_box hf ho hb (hz.trans (min_le_right _ _))
  filter_upwards [(h f hf ho hρ (hz.trans (min_le_left _ _))).2 i] with x hx
  exact fun h' => (hx h').2

end Diagonal.CompactFits

