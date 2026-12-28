-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsKernel
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

def core (d : ℝ) := {t : ℝ | |t| < 1-64*d}
def wide (d : ℝ) := {t : ℝ | |t| < 1-8*d}

structure Support (d : ℝ) (V : ℝ → ℝ) where
  a : ℝ
  c : ℝ
  convex : ConvexOn ℝ (wide d) V
  height : ∀ t ∈ wide d, 0 ≤ V t + a + c*t ∧ V t + a + c*t ≤ 2*d/(1-|t|)

variable {d : ℝ} {V g : ℝ → ℝ}

theorem wide_interior {t : ℝ} (ht : t ∈ wide d) : t ∈ interior (wide d) := by
  have ho : IsOpen (wide d) := isOpen_lt continuous_abs continuous_const
  rwa [ho.interior_eq]

theorem length_local (hd : 0 ≤ d) (h : Support d V) (hg : Curvature (core d) V g)
    {t a b : ℝ} (ht : t ∈ core d) (ha : |a| ≤ |t|) (hb : |b| ≤ |t|)
    (hab : a ≤ b) (hl : b-a ≤ 1-|t|) :
    pathLength a b g ≤ 4*Real.sqrt d * kernel t := by
  let w := 1-|t|
  let l := -((1+|t|)/2)
  let r := (1+|t|)/2
  change |t| < 1-64*d at ht
  have hw : 0 < w := by unfold w; linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have he : |l| = r := abs_of_nonpos (by change -r ≤ 0; linarith) |>.trans (neg_neg r)
  have h1 : l ∈ wide d := by change |l| < 1-8*d; rw [he]; unfold r; linarith
  have h2 : r ∈ wide d := by change |r| < 1-8*d; rw [abs_of_nonneg hr]; unfold r; linarith
  have h3 : a ∈ wide d := by change |a| < 1-8*d; linarith
  have h4 : b ∈ wide d := by change |b| < 1-8*d; linarith
  have h5 : w/2 ≤ a-l := by unfold w l; linarith [(abs_le.mp ha).1]
  have h6 : w/2 ≤ r-b := by unfold w r; linarith [(abs_le.mp hb).2]
  have h7 := h.convex.slope_le_leftDeriv h1 h3 (by linarith)
    (h.convex.differentiableWithinAt_Iio_of_mem_interior (wide_interior h3))
  have h8 := h7.trans (h.convex.leftDeriv_le_rightDeriv_of_mem_interior (wide_interior h3))
  have h9 := h.convex.rightDeriv_le_slope h4 h2 (by linarith)
    (h.convex.differentiableWithinAt_Ioi_of_mem_interior (wide_interior h4))
  rw [slope_def_field] at h8 h9
  have h10 : V l + h.a + h.c*l ≤ 4*d/w := by
    refine (h.height _ h1).2.trans ?_
    rw [he,show 1-r=w/2 by unfold r w; ring]
    exact le_of_eq (by ring)
  have h11 : V r + h.a + h.c*r ≤ 4*d/w := by
    refine (h.height _ h2).2.trans ?_
    rw [abs_of_nonneg hr,show 1-r=w/2 by unfold r w; ring]
    exact le_of_eq (by ring)
  have h12 : 4*d/w = (8*d/w^2)*(w/2) := by field_simp; ring
  rw [h12] at h10 h11
  have h13 : -h.c-8*d/w^2 ≤ derivWithin V (Ioi a) a := by
    apply le_trans _ h8
    rw [le_div_iff₀ (by linarith : 0 < a-l)]
    linarith only [h10,(h.height _ h3).1,
      mul_le_mul_of_nonneg_left h5 (show 0 ≤ 8*d/w^2 by positivity)]
  have h14 : derivWithin V (Ioi b) b ≤ -h.c+8*d/w^2 := by
    apply h9.trans
    rw [div_le_iff₀ (by linarith : 0 < r-b)]
    linarith only [h11,(h.height _ h4).1,
      mul_le_mul_of_nonneg_left h6 (show 0 ≤ 8*d/w^2 by positivity)]
  obtain ⟨hi,hj,hk⟩ := ac_mass hg (ha.trans_lt ht) (hb.trans_lt ht) hab
  have ht' : |t| < 1 := by linarith
  rcases hab.eq_or_lt with rfl | hab
  · simp only [pathLength,integral_Icc_eq_integral_Ioc,Ioc_self,setIntegral_empty]
    exact mul_nonneg (by positivity) (kernel_nn _)
  have hm : (volume.restrict (Icc a b)).real univ = b-a := by
    simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hum : 0 < (volume.restrict (Icc a b)).real univ := by rw [hm]; linarith
  have hle : (∫ x in Icc a b, speed g x^2) ≤ 16*d/w^2 := by
    simp only [div_eq_mul_inv] at h13 h14 ⊢
    linarith only [hk,h13,h14]
  refine (cell_cauchy hum hi hj hle).trans ?_
  rw [hm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by positivity) (kernel_nn _),?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hd,kernel_sq _ ht']
  refine (mul_le_mul_of_nonneg_right hl (show 0 ≤ 16*d/w^2 by positivity)).trans ?_
  change w * _ ≤ _ * (1 / w)
  exact le_of_eq (by field_simp; ring)

def distance (g : ℝ → ℝ) (x y : ℝ) := pathLength (min x y) (max x y) g

theorem dist_eq (g : ℝ → ℝ) (x y : ℝ) :
    distance g x y = |∫ z in x..y, speed g z| := by
  have hh (a b : ℝ) (hab : a ≤ b) : |∫ z in a..b, speed g z| = pathLength a b g := by
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
      abs_of_nonneg (integral_nonneg (speed_nonneg _))]
    rfl
  rcases le_total x y with h | h
  · rw [hh _ _ h,distance,min_eq_left h,max_eq_right h]
  rw [intervalIntegral.integral_symm,abs_neg,hh _ _ h,distance,min_eq_right h,max_eq_left h]

theorem dist_triangle (hg : Curvature (core d) V g) {x y z : ℝ}
    (hx : x ∈ core d) (hy : y ∈ core d) (hz : z ∈ core d) :
    distance g x z ≤ distance g x y + distance g y z := by
  have hi (a b : ℝ) (ha : a ∈ core d) (hb : b ∈ core d) :
      IntervalIntegrable (speed g) volume a b := by
    rcases le_total a b with h | h
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (ac_mass hg ha hb h).1
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (ac_mass hg hb ha h).1).symm
  rw [dist_eq,dist_eq,dist_eq,← intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ hx hy) (hi _ _ hy hz)]
  exact abs_add_le _ _

theorem length_bound (hd : 0 ≤ d) (h : Support d V) (hg : Curvature (core d) V g)
    {t : ℝ} (ht : t ∈ core d) :
    distance g 0 t ≤ 16*Real.sqrt d * kernel t := by
  have hz : (0:ℝ) ∈ core d := by change |(0:ℝ)| < 1-64*d; exact (abs_zero.le.trans (abs_nonneg t)).trans_lt ht
  have aux (m : ℕ) (t : ℝ) (ht : t ∈ core d) (hm : |t| ≤ m*(1-|t|)) :
      distance g 0 t ≤ 16*Real.sqrt d * kernel t := by
    induction m generalizing t with
    | zero =>
      have he : t = 0 := abs_nonpos_iff.mp (by simpa using hm)
      rw [he,dist_eq,intervalIntegral.integral_same,abs_zero]
      exact mul_nonneg (by positivity) (kernel_nn _)
    | succ m ih =>
      have ht' : |t| < 1 := by change |t| < 1-64*d at ht; linarith
      have loc (u : ℝ) (hu : |u| ≤ |t|) (hle : |t-u| ≤ 1-|t|) :
          distance g u t ≤ 4*Real.sqrt d * kernel t := by
        rcases le_total u t with hu' | hu'
        · rw [distance,min_eq_left hu',max_eq_right hu']
          exact length_local hd h hg ht hu le_rfl hu' ((le_abs_self _).trans hle)
        rw [distance,min_eq_right hu',max_eq_left hu']
        exact length_local hd h hg ht le_rfl hu hu' (by linarith [neg_le_abs (t-u)])
      by_cases hs : |t| ≤ 1/2
      · exact (loc 0 (by simp) (by rw [sub_zero]; linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg d]) (kernel_nn _))
      have hu : ∃ u, |u| = 2*|t|-1 ∧ |t-u| ≤ 1-|t| := by
        rcases le_total 0 t with hx | hx
        · refine ⟨2*t-1,?_,?_⟩ <;> rw [abs_of_nonneg hx] at * <;>
            first | rw [abs_of_nonneg (by linarith : 0 ≤ 2*t-1)] | exact abs_le.mpr ⟨by linarith,by linarith⟩
        refine ⟨2*t+1,?_,?_⟩ <;> rw [abs_of_nonpos hx] at *
        · rw [abs_of_nonpos (by linarith : 2*t+1 ≤ 0)]; ring
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      obtain ⟨u,hu,hu'⟩ := hu
      have hle : |u| ≤ |t| := by linarith
      have ht'' : u ∈ core d := hle.trans_lt ht
      have hm' : |u| ≤ m*(1-|u|) := by
        rw [Nat.cast_succ] at hm
        rw [hu]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr ht'.le)]
      have hk : kernel u ≤ 3/4*kernel t := by
        apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (kernel_nn t))
        rw [mul_pow,kernel_sq _ (hle.trans_lt ht'),kernel_sq _ ht',hu,
          show 1-(2*|t|-1) = 2*(1-|t|) by ring]
        field_simp
        linarith
      refine (dist_triangle hg hz ht'' ht).trans ?_
      linarith only [ih u ht'' hm',loc u hle hu',mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg d)]
  have ht' : |t| < 1 := by change |t| < 1-64*d at ht; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (|t|/(1-|t|))
  exact aux m t ht ((div_lt_iff₀ (by linarith : 0 < 1-|t|)).mp hm).le

end Diagonal.Paths
