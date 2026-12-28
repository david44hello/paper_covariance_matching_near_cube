-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLength
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {i : Fin (n+1)} {A q d : ℝ}

theorem log_loss {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1/2) :
    0 ≤ -Real.log (1-x) ∧ -Real.log (1-x) ≤ 2*x := by
  have hh : 0 < 1-x := by linarith
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at hu
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hh.le (by linarith)),hu.trans ?_⟩
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hh]
  nlinarith

theorem support_of_expansion (E : Expansion (marginal f i) A q)
    (hc : ConvexOn ℝ (wide (A*q)) (potential f i)) :
    Nonempty (Support (A*q) (potential f i)) := by
  refine ⟨E.h,E.slope,hc,?_⟩
  intro t ht
  have hd := (abs_nonneg _).trans E.height
  change |t| < 1-8*(A*q) at ht
  have ht' : |t| < 1 := by linarith
  have hu := E.bounds t ht'
  have he : E.u t ≤ A*q/(1-|t|) := (le_div_iff₀ (by linarith)).mpr hu.2.2
  have h0 : E.u t ≤ 1/2 := he.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hh := log_loss hu.1 h0
  rw [potential,E.formula t ht',Real.log_mul (Real.exp_pos _).ne' (by linarith),Real.log_exp]
  rw [show 2*(A*q)/(1-|t|) = 2*(A*q/(1-|t|)) by ring]
  constructor <;> linarith only [hh.1,hh.2,he]

def majorant (d t : ℝ) := 16*Real.sqrt d * kernel t

theorem major_nn (d x : ℝ) : 0 ≤ majorant d x :=
  mul_nonneg (by positivity) (kernel_nn _)

theorem major_sq (hd : 0 ≤ d) (t : ℝ) (ht : |t| < 1) :
    majorant d t^2 = 256*(d/(1-|t|)) := by
  rw [majorant,mul_pow,mul_pow,Real.sq_sqrt hd,kernel_sq _ ht]
  ring

theorem major_bad (hd : 0 ≤ d) {t : ℝ} (ht : |t| < 1) (h : t ∉ core d) :
    1 ≤ majorant d t := by
  apply le_of_sq_le_sq _ (major_nn _ _)
  rw [major_sq hd t ht, ← mul_div_assoc,le_div_iff₀ (by linarith)]
  change ¬|t| < 1-64*d at h
  linarith

theorem expansion_bounds (E : Expansion (marginal f i) A q)
    (hq : A*q ≤ 1/512) {t : ℝ} (ht : |t| < 1) :
    |2*marginal f i t - 1| ≤ majorant (A*q) t ∧ marginal f i t ≤ 1 := by
  let d := A*q
  have hd : 0 ≤ d := (abs_nonneg _).trans E.height
  have hu := E.bounds t ht
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  have h1 : |E.slope| ≤ Real.sqrt d := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,hsq]; exact E.tilt
  have h2 : |E.h| ≤ Real.sqrt d := by
    have h3 : d ≤ 1/512 := hq
    exact E.height.trans (by nlinarith [Real.sqrt_nonneg d])
  have h3 : |E.h + E.slope*t| ≤ 2*Real.sqrt d := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [h2,h1,mul_le_of_le_one_right (abs_nonneg E.slope) ht.le]
  have h4 : Real.sqrt d ≤ 1/16 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by unfold d; linarith⟩
  have h5 := Real.abs_exp_sub_one_le (show |E.h+E.slope*t| ≤ 1 by linarith)
  rw [E.formula _ ht]
  refine ⟨?_,by nlinarith [(Real.exp_pos (E.h+E.slope*t)),hu.1,
    (abs_le.mp h5).2,E.formula _ ht]⟩
  have h6 : 16*E.u t ≤ majorant d t := by
    apply le_of_sq_le_sq _ (major_nn _ _)
    rw [major_sq hd t ht]
    have h7 : E.u t ≤ d/(1-|t|) := (le_div_iff₀ (by linarith)).mpr hu.2.2
    nlinarith [hu.1,hu.2.1]
  have h7 : 16*Real.sqrt d ≤ majorant d t :=
    le_mul_of_one_le_right (by positivity) (kernel_ge _ ht)
  rw [show Real.exp (E.h+E.slope*t)*(1-E.u t)-1 =
    (Real.exp (E.h+E.slope*t)-1)*(1-E.u t)-E.u t by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2.1),abs_of_nonneg hu.1]
  change _ ≤ majorant d t
  linarith only [mul_le_of_le_one_right (abs_nonneg (Real.exp (E.h+E.slope*t)-1))
    (show 1-E.u t ≤ 1 by linarith [hu.1]),h5,h3,h6,h7,major_nn d t]


theorem gap_bound {V : ℝ → ℝ} (hd : 0 ≤ d) (h : Support d V)
    {t u : ℝ} (ht : t ∈ core d) (hu : u ∈ core d) :
    Real.exp (gap V t u) - 1 ≤ (majorant d t + majorant d u)^2 := by
  have hw (x : ℝ) (hx : x ∈ core d) :
      x ∈ wide d ∧ |x| < 1 ∧ d/(1-|x|) ≤ 1/64 := by
    change |x| < 1-64*d at hx
    refine ⟨show |x| < 1-8*d by linarith,by linarith,?_⟩
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨ht1,ht2,ht3⟩ := hw _ ht
  obtain ⟨hu1,hu2,hu3⟩ := hw _ hu
  have hx : (t+u)/2 ∈ wide d := by
    change |(t+u)/2| < 1-8*d
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |t| < 1-8*d at ht1
    change |u| < 1-8*d at hu1
    linarith [abs_add_le t u]
  have he : gap V t u ≤ d/(1-|t|)+d/(1-|u|) := by
    unfold gap
    rw [show d/(1-|t|) = (2*d/(1-|t|))/2 by ring, show d/(1-|u|) = (2*d/(1-|u|))/2 by ring]
    linarith only [(h.height _ ht1).2,(h.height _ hu1).2,(h.height _ hx).1]
  rcases le_total (gap V t u) 0 with h0 | h0
  · exact (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h0)).trans (sq_nonneg _)
  have h1 := Real.abs_exp_sub_one_le (show |gap V t u| ≤ 1 by rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at h1
  linarith only [(le_abs_self _).trans h1,he,h0,major_sq hd _ ht2,major_sq hd _ hu2,
    mul_nonneg (major_nn d t) (major_nn d u)]

theorem core_row {s : ℝ} (E : Expansion (marginal f i) A q)
    (hq : A*q ≤ 1/512) (S : Sections f i (s^2)) (hI : S.I = core (A*q))
    (hc : ConvexOn ℝ (wide (A*q)) (potential f i)) :
    ∃ D : Row f i s (32*Real.sqrt (A*q)), D.S = S := by
  obtain ⟨h⟩ := support_of_expansion E hc
  have hd := (abs_nonneg _).trans E.height
  have hh : Eval (fun t => line t * majorant (A*q) t) (32*Real.sqrt (A*q)) := by
    convert kernel_mean.mul (16*Real.sqrt (A*q)) using 1
    · ext t
      unfold majorant
      ring
    ring
  refine ⟨⟨S,?_,?_,majorant (A*q),major_nn _,?_,hh.1,hh.2.le,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [hI]
    intro t ht
    change |t| < 1-64*(A*q)
    linarith
  · rw [hI]
    intro t ht
    change |t| < 1-64*(A*q) at ht
    linarith
  · intro t ht
    unfold majorant
    linarith only [mul_le_mul_of_nonneg_left (kernel_small t ht) (Real.sqrt_nonneg (A*q))]
  · exact fun _ ht => (expansion_bounds E hq ht).1
  · exact fun _ ht => (expansion_bounds E hq ht).2
  · rw [hI]
    exact fun _ ht hbad => major_bad hd ht hbad
  · rw [hI]
    exact fun _ ht _ hu => gap_bound hd h ht hu
  · rw [hI]
    exact fun _ ht => length_bound hd h (hI ▸ S.curve) ht

end Diagonal.Paths
