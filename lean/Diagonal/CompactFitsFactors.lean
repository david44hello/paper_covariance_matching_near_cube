-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsBox
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

namespace Profile

open OneDim.Projection

theorem log_sum_convex (a : ℝ) (ha : 0 < a) :
    ConvexOn ℝ univ (fun t => Real.log (a+Real.exp t)) := by
  let F := fun t => Real.log (a+Real.exp t)
  let G := fun t => Real.exp t / (a+Real.exp t)
  have hf (x : ℝ) : HasDerivAt F (G x) x :=
    ((Real.hasDerivAt_exp x).const_add a).log (by positivity)
  have hg (x : ℝ) : HasDerivAt G (a*Real.exp x / (a+Real.exp x)^2) x := by
    have h := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add a)
      (by positivity)
    rw [show Real.exp x * (a+Real.exp x) - Real.exp x * Real.exp x = a*Real.exp x by ring] at h
    exact h
  have h1 : Differentiable ℝ F := fun x => (hf x).differentiableAt
  have h2 : deriv F = G := funext fun x => (hf x).deriv
  refine convexOn_of_deriv2_nonneg convex_univ h1.continuous.continuousOn h1.differentiableOn ?_ ?_
  · rw [h2]
    exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
  intro x _
  change 0 ≤ deriv (deriv F) x
  rw [h2,(hg x).deriv]
  positivity

structure Weight (W : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < W x
  cont : Continuous W
  lc : ConcaveOn ℝ univ (fun t => Real.log (W t))

theorem exp_weight : Weight Real.exp := by
  refine ⟨Real.exp_pos,Real.continuous_exp,convex_univ,?_⟩
  intro x _ y _ a b _ _ _
  simp

theorem inc_weight {q p : ℝ} (hq : 1 < q) (hp : 0 < p) : Weight (inc q p) := by
  have hq' := sub_pos.mpr hq
  have h0 : 0 < q := by linarith
  have he (x) : Real.log (inc q p x) =
      Real.log ((q-1)*p) + 2*x - (Real.log (q*p + Real.exp x) + Real.log (p + Real.exp x)) := by
    rw [inc_eq hq.le hp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,
      Real.log_mul (by positivity : q*p+Real.exp x ≠ 0) (by positivity)]
    norm_num
  refine ⟨fun x => by rw [inc_eq hq.le hp]; positivity,inc_cont hq.le hp,convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h1 := (log_sum_convex (q*p) (by positivity)).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := (log_sum_convex p hp).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul,he] at h1 h2 ⊢
  linarith only [h1,h2,congrArg (fun u => u*Real.log ((q-1)*p)) hab]

variable {U V W : ℝ → ℝ} {g : Density n}

theorem multiply (hw : Weight W) (hg : BoxFunction g) (v : Diagonal.V n) :
    BoxFunction (fun x => W (L v x) * g x) := by
  have hc := hw.cont.comp (show Continuous (L v) by unfold L; fun_prop)
  have he : {x | 0 < W (L v x)*g x} = {x | 0 < g x} :=
    Set.ext fun x => mul_pos_iff_of_pos_left (hw.pos _)
  refine ⟨fun x => mul_nonneg (hw.pos _).le (hg.nn x),
    fun x hx => by rw [hg.off _ hx,mul_zero],hc.measurable.mul hg.meas,?_,?_⟩
  · obtain ⟨M,hM⟩ := hg.bound
    obtain ⟨y,_,hy⟩ := (Q_body n).1.exists_isMaxOn
      (show (Q n).Nonempty from ⟨0,fun _ => by simp⟩) hc.continuousOn
    refine ⟨W (L v y)*M,fun x => ?_⟩
    by_cases hx : x ∈ Q n
    · exact mul_le_mul (hy hx) (hM x) (hg.nn x) (hw.pos _).le
    rw [hg.off _ hx,mul_zero]
    exact mul_nonneg (hw.pos _).le ((hg.nn x).trans (hM x))
  rw [he]
  refine ⟨hg.lc.1,?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hg.lc.1 hx hy ha hb hab
  have h1 := hg.lc.2 hx hy ha hb hab
  have h2 := hw.lc.2 (mem_univ (L v x)) (mem_univ (L v y)) ha hb hab
  have h3 : L v (a • x + b • y) = a*L v x + b*L v y := by
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm (v _)]
  change 0 < g x at hx
  change 0 < g y at hy
  change 0 < g (a • x+b • y) at hz
  dsimp only
  rw [Real.log_mul (hw.pos _).ne' hx.ne',Real.log_mul (hw.pos _).ne' hy.ne',
    Real.log_mul (hw.pos _).ne' hz.ne',h3]
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith only [h1,h2]

/-- Midpoint comparison for the three strictly positive weights, using
the bounded log-concave Prékopa-Leindler theorem of §2. -/
theorem compare (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (s t : ℝ)
    (v : Diagonal.V n) (hu : Weight U) (hv : Weight V) (hw : Weight W)
    (hp : ∀ x y : Diagonal.V n, U (L v x) * V (L v y) ≤
      W (L v (fun j => (x j + y j)/2))^2) :
    profile f i v U s * profile f i v V t ≤ profile f i v W ((s+t)/2)^2 := by
  have hg := box_of_law hf ho
  have ha := multiply hu (hg.slice i s) v
  have hb := multiply hv (hg.slice i t) v
  have hc := multiply hw (hg.slice i ((s+t)/2)) v
  have h0 : 0 ≤ profile f i v U s := integral_nonneg ha.nn
  have h1 : 0 ≤ profile f i v V t := integral_nonneg hb.nn
  rcases h0.eq_or_lt with hh|h0
  · rw [← hh,zero_mul]; exact sq_nonneg _
  rcases h1.eq_or_lt with hh|h1
  · rw [← hh,mul_zero]; exact sq_nonneg _
  have hch : Chord (fun x => U (L v x)*sectionAt f i s x)
      (fun x => V (L v x)*sectionAt f i t x)
      (fun x => W (L v x)*sectionAt f i ((s+t)/2) x) (1/2) (1/2) := by
    intro x y hx hy
    have hx' := (mul_pos_iff_of_pos_left (hu.pos _)).mp hx
    have hy' := (mul_pos_iff_of_pos_left (hv.pos _)).mp hy
    have hz := (hg.chord (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).sectionAt i s t x y hx' hy'
    rw [show 1/2*s+1/2*t = (s+t)/2 by ring] at hz
    rw [
      show (1/2:ℝ) • x + (1/2:ℝ) • y = fun j => (x j+y j)/2 by
        ext j; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring] at hz ⊢
    have hl := Real.log_le_log (mul_pos (hu.pos _) (hv.pos _)) (hp x y)
    rw [Real.log_mul (hu.pos _).ne' (hv.pos _).ne',Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    refine ⟨mul_pos (hw.pos _) hz.1,?_⟩
    rw [Real.log_mul (hu.pos _).ne' hx'.ne',Real.log_mul (hv.pos _).ne' hy'.ne',
      Real.log_mul (hw.pos _).ne' hz.1.ne']
    linarith only [hl,hz.2]
  have he := pl_box n ha hb hc h0 h1 (by norm_num) (by norm_num) (by norm_num) hch
  unfold profile at h0 h1
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  rw [sq (Real.exp _),← Real.exp_add,
    show ∀ a b : ℝ, 1/2*a+1/2*b+(1/2*a+1/2*b)=a+b by intro a b; ring,
    Real.exp_add, Real.exp_log h0,Real.exp_log h1] at h2
  exact h2

end Profile
end Diagonal.CompactFits

