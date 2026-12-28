-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsTransport
public import Diagonal.CompactTestsDifferences
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


abbrev outer := lineBox (7/8)
abbrev square := lineBox (9/16)
abbrev middle := lineBox (1/2)

structure Patch (F : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  bdd : ∀ x ∈ outer, ∀ y ∈ outer, |F x y| ≤ 1
  convex : ∀ x ∈ outer, ∀ y ∈ outer, ∀ u ∈ outer, ∀ v ∈ outer,
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    F (a*x+b*u) (a*y+b*v) ≤ a * F x y + b * F u v

variable {F : ℝ → ℝ → ℝ} {δ β : ℝ}

namespace Patch
variable (p : Patch F)

theorem swap (p : Patch F) : Patch (fun x y => F y x) := by
  refine ⟨p.cont.comp continuous_swap, fun x hx y hy => p.bdd y hy x hx,
    fun x hx y hy u hu v hv => p.convex y hy x hx v hv u hu⟩

theorem cv (p : Patch F) {x : ℝ} (hx : x ∈ outer) : ConvexOn ℝ outer (F x) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro y hy z hz a b ha hb hab
  have h := p.convex x hx y hy x hx z hz a b ha hb hab
  rw [← add_mul,hab,one_mul] at h
  exact h

theorem at_x (p : Patch F) (x : ℝ) : Continuous (F x) :=
  p.cont.comp (continuous_const.prodMk continuous_id)

theorem half (p : Patch F) {x y u v : ℝ} (hx : x ∈ outer) (hy : y ∈ outer)
    (hu : u ∈ outer) (hv : v ∈ outer) :
    2 * F ((x+u)/2) ((y+v)/2) ≤ F x y + F u v := by
  have h := p.convex x hx y hy u hu v hv (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1/2*x + 1/2*u = (x+u)/2 by ring,
    show 1/2*y + 1/2*v = (y+v)/2 by ring] at h
  linarith

end Patch

theorem sq_out {x : ℝ} (hx : x ∈ square) : x ∈ outer :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

def energy (F : ℝ → ℝ → ℝ) :=
  ∫ y in square, diff (fun x => F x y) 0 (9/16)

theorem diff_cont (p : Patch F) (x h : ℝ) :
    Continuous (fun y => diff (fun u => F u y) x h) :=
  ((p.at_x _).add (p.at_x _)).sub (continuous_const.mul (p.at_x _))

theorem diff_nn (p : Patch F) {y : ℝ} (hy : y ∈ square) :
    0 ≤ diff (fun x => F x y) 0 (9/16) :=
  convex_gap (p.swap.cv (sq_out hy)) (by constructor <;> norm_num) (by constructor <;> norm_num)

theorem energy_nn (p : Patch F) : 0 ≤ energy F :=
  integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (show MeasurableSet square from measurableSet_Icc)] with y hy
    exact diff_nn p hy)


namespace Chord

theorem pointwise (c : Chord F δ β) (p : Patch F) {s R : ℝ} (hs : s ∈ core)
    (hr : R ≤ 1/16) (hz : 5 * |c.a.q s - c.b.q s| ≤ R) :
    diff (fun x => F x (c.y s)) 0 (9/16) ≤ 2 * c.excess s + diff (F 0) (c.y s) R := by
  let α := (9/16) / c.t
  have ht := c.lo
  have ht' := c.hi
  have ht0 : 0 < c.t := by linarith
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 9/10 := (div_le_iff₀ ht0).mpr (by linarith)
  have hat : α * c.t = 9/16 := div_mul_cancel₀ _ ht0.ne'
  let z := α*(c.a.q s - c.b.q s) / (2*(1-α))
  have hz' : |z| ≤ R := by
    unfold z
    rw [abs_div,abs_mul,abs_of_pos ha, abs_of_pos (show 0 < 2*(1-α) by linarith),
      div_le_iff₀ (by linarith : 0 < 2*(1-α))]
    have hr0 : 0 ≤ R := by linarith [abs_nonneg (c.a.q s - c.b.q s)]
    linarith only [hz, mul_le_mul_of_nonneg_right ha' hr0,
      mul_le_mul_of_nonneg_right ha' (abs_nonneg (c.a.q s - c.b.q s)),
      abs_nonneg (c.a.q s - c.b.q s)]
  have hu : |c.a.q s| ≤ 13/16 := core_bound c.a.path hs
  have hv : |c.b.q s| ≤ 13/16 := core_bound c.b.path hs
  have hu' : c.a.q s ∈ outer := in_box.mpr (by linarith)
  have hv' : c.b.q s ∈ outer := in_box.mpr (by linarith)
  have h0 : (0:ℝ) ∈ outer := ⟨by norm_num,by norm_num⟩
  have hy : c.y s = (c.a.q s + c.b.q s)/2 := rfl
  have hyz : c.y s - z ∈ outer ∧ c.y s + z ∈ outer := by
    rw [abs_le] at hu hv hz'
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have h1 := p.convex c.t ⟨by linarith,by linarith⟩ _ hu' 0 h0 _ hyz.1 α (1-α)
    ha.le (by linarith) (by ring)
  have h2 := p.convex (-c.t) ⟨by linarith,by linarith⟩ _ hv' 0 h0 _ hyz.2 α (1-α)
    ha.le (by linarith) (by ring)
  have hz0 : z * (2*(1-α)) = α*(c.a.q s - c.b.q s) :=
    div_mul_cancel₀ _ (by linarith)
  rw [mul_zero,add_zero,hat,show α * c.a.q s + (1-α)*(c.y s-z) = c.y s by
    linarith only [hz0,congrArg (fun w => α*w) hy]] at h1
  rw [mul_zero,add_zero,mul_neg,hat,show α * c.b.q s + (1-α)*(c.y s+z) = c.y s by
    linarith only [hz0,congrArg (fun w => α*w) hy]] at h2
  have hh : ConvexOn ℝ (lineBox (1/16)) (fun x => F 0 (c.y s+x)) := by
    have hh (x : ℝ) (hx : x ∈ lineBox (1/16)) : c.y s+x ∈ outer := by
      have hxx := in_box.mp hx
      rw [abs_le] at hu hv hxx
      exact ⟨by linarith,by linarith⟩
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy' u v hu₀ hv₀ huv
    have hi := (p.cv h0).2 (hh x hx) (hh y hy') hu₀ hv₀ huv
    simp only [smul_eq_mul] at hi ⊢
    rw [show u*(c.y s+x)+v*(c.y s+y) = c.y s + (u*x+v*y) by
      linarith only [congrArg (fun w => w*c.y s) huv]] at hi
    exact hi
  have h3 := gap_mono hh hz' (by linarith)
  have h4 := convex_gap (p.cv h0) hyz.1 hyz.2
  have hd := c.core_gap hs
  unfold deficit at hd
  simp only [diff,zero_add,zero_sub,add_zero,← sub_eq_add_neg] at h3 h4 ⊢
  linarith only [h1,h2,h3,hd.2,
    mul_le_mul_of_nonneg_left hd.1 (show 0 ≤ 1-α by linarith),
    mul_nonneg ha.le h4]

end Chord


theorem energy_le (p : Patch F) : energy F ≤ 5 := by
  have hi := (diff_cont p 0 (9/16)).continuousOn.integrableOn_Icc (μ := volume)
    (a := -(9/16)) (b := 9/16)
  have he : (∫ _ in square, (4:ℝ)) ≤ 5 := by
    rw [setIntegral_const,smul_eq_mul]
    norm_num [square,lineBox,Real.volume_real_Icc]
  refine le_trans (setIntegral_mono_on hi
    (continuous_const.continuousOn.integrableOn_Icc) measurableSet_Icc ?_) he
  intro y hy
  have h1 := p.bdd (9/16) ⟨by norm_num,by norm_num⟩ y (sq_out hy)
  have h2 := p.bdd (-(9/16)) ⟨by norm_num,by norm_num⟩ y (sq_out hy)
  have h3 := p.bdd 0 ⟨by norm_num,by norm_num⟩ y (sq_out hy)
  simp only [diff,zero_add,zero_sub]
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp h3).1]

theorem Chord.pure (c : Chord F δ β) (p : Patch F) :
    energy F ≤ 8*δ + 32000*(4096*δ + 2*β) := by
  have hn : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1), 0 ≤ c.excess s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact c.nonnegative hs
  have hd := (integral_nonneg_of_ae hn).trans c.integral.2
  have hp := (sq_nonneg _).trans c.drift
  let R := 5*Real.sqrt (4096*δ + 2*β)
  have hr : R^2 = 25*(4096*δ + 2*β) := by
    unfold R
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rcases le_or_gt R (1/16) with hR|hR
  · let g := fun y => diff (fun x => F x y) 0 (9/16)
    let j := fun y => diff (F 0) y R
    let k := fun y => max (g y - j y) 0
    have hj : Continuous j := by have := p.at_x 0; unfold j diff; fun_prop
    have hk : Continuous k := ((diff_cont p _ _).sub hj).max continuous_const
    have h1 : (∫ x in square, k x) ≤ 4 * ∫ s in core, 2 * c.excess s := by
      apply pullback hk c.a.path c.b.path (fun _ _ => le_max_right _ _)
        (Integrable.const_mul c.integral.1 2)
      intro s hs
      have hz : 5 * |c.a.q s - c.b.q s| ≤ R := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 5)
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (c.separation hs)
      exact max_le (sub_le_iff_le_add.mpr (c.pointwise p hs hR hz))
        (mul_nonneg (by norm_num) (c.nonnegative (core_sub hs)))
    rw [integral_const_mul] at h1
    have h2 := (setIntegral_mono_set c.integral.1 hn
      (Eventually.of_forall core_sub)).trans c.integral.2
    have h0 : (0:ℝ) ∈ outer := ⟨by norm_num,by norm_num⟩
    have h3 : diff (F 0) 0 (7/8) ≤ 4 := by
      simp only [diff,zero_add,zero_sub]
      linarith [(abs_le.mp (p.bdd _ h0 (7/8) ⟨by norm_num,le_rfl⟩)).2,
        (abs_le.mp (p.bdd _ h0 (-(7/8)) ⟨le_rfl,by norm_num⟩)).2,(abs_le.mp (p.bdd _ h0 _ h0)).1]
    have h4 : (∫ y in square, j y) ≤ 64 * R^2 * 4 :=
      (integrated_gap (p.at_x _) (p.cv h0) (by unfold R; positivity)
        (by linarith) (by linarith) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hg : IntegrableOn g square := (diff_cont p _ _).continuousOn.integrableOn_Icc
    have hj' : IntegrableOn j square := hj.continuousOn.integrableOn_Icc
    have hk' : IntegrableOn k square := hk.continuousOn.integrableOn_Icc
    have hl : (∫ y in square, g y - j y) ≤ ∫ y in square, k y :=
      setIntegral_mono_on (hg.sub hj') hk' measurableSet_Icc (fun _ _ => le_max_left _ _)
    rw [integral_sub hg hj'] at hl
    change (∫ y in square, g y) ≤ _
    linarith only [h1,h2,h4,hl,hr,hd,hp]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) hR.le 2
  linarith only [h,hr,energy_le p,hd]

end Diagonal.CompactTests

