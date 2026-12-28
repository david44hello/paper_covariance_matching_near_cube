-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.PriceConcave

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Diagonal.Transition.Pairs

theorem pos_part_off {x : ℝ} (hx : 1 ≤ |x|) : max 0 (1-x^2) = 0 :=
  max_eq_left (by nlinarith [sq_abs x])

theorem pos_part_on {x : ℝ} (hx : |x| ≤ 1) : max 0 (1-x^2) = 1-x^2 :=
  max_eq_right (by nlinarith [sq_abs x,abs_nonneg x])

theorem slope_le (x : ℝ) : |endpointSlope x| ≤ 1 := by
  have hm := abs_of_nonneg (le_max_left 0 (1-x^2))
  rw [endpointSlope,abs_mul,abs_neg,hm]
  rcases le_total |x| 1 with hx|hx
  · exact (mul_le_of_le_one_right (abs_nonneg _)
      (max_le zero_le_one (sub_le_self _ (sq_nonneg _)))).trans hx
  rw [pos_part_off hx,mul_zero]
  exact zero_le_one

theorem w_diff (x y : ℝ) : |endpointWeight x - endpointWeight y| ≤ |x-y| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (endpointWeight_deriv z).differentiableAt)
    (fun z _ => by rw [(endpointWeight_deriv z).deriv,Real.norm_eq_abs]; exact slope_le z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem slope_diff_boundary {x y : ℝ} (hx : |x| ≤ 1) (hy : 1 ≤ |y|) :
    |endpointSlope x - endpointSlope y| ≤ 4*|x-y| := by
  rw [endpointSlope,endpointSlope,pos_part_on hx,pos_part_off hy,mul_zero,sub_zero,
    abs_mul,abs_neg,abs_of_nonneg (by nlinarith [sq_abs x,abs_nonneg x] : 0 ≤ 1-x^2)]
  have h := (abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)
  have h' := mul_le_of_le_one_left (by nlinarith [sq_abs x,abs_nonneg x] : 0 ≤ 1-x^2) hx
  nlinarith [sq_abs x,sq_nonneg (1-|x|),abs_nonneg (x-y)]

theorem slope_diff (x y : ℝ) : |endpointSlope x - endpointSlope y| ≤ 4*|x-y| := by
  rcases le_total |x| 1 with hx|hx <;> rcases le_total |y| 1 with hy|hy
  · have he : endpointSlope x - endpointSlope y = (x-y)*(x^2+x*y+y^2-1) := by
      rw [endpointSlope,endpointSlope,pos_part_on hx,pos_part_on hy]
      ring
    have hb : |x^2+x*y+y^2-1| ≤ 4 := by
      have h1 : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
      have h2 : y^2 ≤ 1 := by nlinarith [sq_abs y,abs_nonneg y]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]
    rw [he,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · exact slope_diff_boundary hx hy
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact slope_diff_boundary hy hx
  simp [endpointSlope,pos_part_off hx,pos_part_off hy]

theorem product_diff {x y v w r : ℝ} (hx : |x| ≤ 1) (hw : |w| ≤ 1)
    (h₁ : |x-y| ≤ 4*r) (h₂ : |v-w| ≤ r) : |x*v-y*w| ≤ 5*r := by
  rw [show x*v-y*w = x*(v-w)+(x-y)*w by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₂,mul_le_of_le_one_left (abs_nonneg (v-w)) hx,
    mul_le_of_le_one_right (abs_nonneg (x-y)) hw]

def firstTerm (x y a b t : ℝ) :=
  a*(endpointSlope (x+a*t)*endpointWeight (y+b*t)) +
    b*(endpointSlope (y+b*t)*endpointWeight (x+a*t))

theorem first_lip (x y : ℝ) {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) (s t : ℝ) :
    |firstTerm x y a b s - firstTerm x y a b t| ≤ 10*|s-t| := by
  have h (x a : ℝ) (h : |a| = 1) : |x+a*s-(x+a*t)| = |s-t| := by
    rw [show x+a*s-(x+a*t) = a*(s-t) by ring,abs_mul,h,one_mul]
  have hd (x y a b : ℝ) (ha : |a| = 1) (hb : |b| = 1) :
      |a * (endpointSlope (x+a*s)*endpointWeight (y+b*s)) -
       a * (endpointSlope (x+a*t)*endpointWeight (y+b*t))| ≤ 5*|s-t| := by
    rw [← mul_sub,abs_mul,ha,one_mul]
    apply product_diff (slope_le _) (by rw [abs_of_nonneg (w_nn _)]; exact w_le _)
    · exact (slope_diff _ _).trans_eq (by rw [h x a ha])
    exact (w_diff _ _).trans_eq (h y b hb)
  unfold firstTerm
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [hd x y a b ha hb,hd y x b a hb ha])

theorem first_bound (x y : ℝ) {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) (t : ℝ) :
    |firstTerm x y a b t| ≤ 2 := by
  have h (x y : ℝ) : |endpointSlope x*endpointWeight y| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (w_nn _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (w_le _)).trans (slope_le _)
  unfold firstTerm
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul a,abs_mul b,ha,hb,one_mul,one_mul]
  exact (add_le_add (h _ _) (h _ _)).trans_eq (by norm_num)

theorem d_weight (x a t : ℝ) :
    HasDerivAt (fun s => endpointWeight (x+a*s)) (a*endpointSlope (x+a*t)) t := by
  simpa [Function.comp_def,mul_comm] using! (endpointWeight_deriv (x+a*t)).comp t
    (((hasDerivAt_id' t).const_mul a).const_add x)

theorem d_pair (x y a b t : ℝ) :
    HasDerivAt (fun s => endpointWeight (x+a*s)*endpointWeight (y+b*s))
      (firstTerm x y a b t) t := by
  convert (d_weight x a t).mul (d_weight y b t) using 1
  unfold firstTerm
  ring

theorem d_slope {x : ℝ} (hx : |x| < 1) (a : ℝ) :
    HasDerivAt (fun t => endpointSlope (x+a*t)) (a*(3*x^2-1)) 0 := by
  have h := endpointSlope_deriv (x := x+a*0) (by simpa using hx)
  simpa [Function.comp_def,mul_comm] using! h.comp (0:ℝ) (((hasDerivAt_id' (0:ℝ)).const_mul a).const_add x)

theorem d_first {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) {a b : ℝ}
    (ha : |a| = 1) (hb : |b| = 1) :
    HasDerivAt (firstTerm x y a b)
      ((3*x^2-1)*endpointWeight y + endpointWeight x*(3*y^2-1) +
        2*(a*endpointSlope x)*(b*endpointSlope y)) 0 := by
  have h := (((d_slope hx a).mul (d_weight y b 0)).const_mul a).add
    (((d_slope hy b).mul (d_weight x a 0)).const_mul b)
  have ha' : a^2 = 1 := by rw [← sq_abs,ha,one_pow]
  have hb' : b^2 = 1 := by rw [← sq_abs,hb,one_pow]
  convert h using 1 <;> try rfl
  simp only [mul_zero,add_zero]
  linear_combination -(3*x^2-1)*endpointWeight y * ha' - (3*y^2-1)*endpointWeight x * hb'

end Diagonal.Transition.Pairs
