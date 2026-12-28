-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

/-! Taper the density continuously above
the cutoff. This preserves the endpoint profile on each admissible slice. -/

def taper (r b w : ℝ) := Real.exp (min 0 (b-r*w))
lemma taper_cont (r b : ℝ) : Continuous (taper r b) := by unfold taper; fun_prop
lemma taper_pos (r b w) : 0 < taper r b w := Real.exp_pos _
lemma taper_one (r b w) : taper r b w ≤ 1 :=
  Real.exp_le_one_iff.mpr (min_le_left _ _)
lemma taper_eq {r b w} : taper r b w = 1 ↔ r*w ≤ b := by
  rw [taper,Real.exp_eq_one_iff,min_eq_left_iff,sub_nonneg]

namespace Data
variable (d : Data) (r b : ℝ)

def tilted (x : V (d.n+1)) := taper r b (d.W x)*d.f x
def profile := Affinity.marginal (d.tilted r b) d.j
lemma tilt_box : BoxFunction (d.tilted r b) := by
  obtain ⟨C,hC⟩ := d.box.bound
  have hc : Continuous d.W := d.cont.fst
  have hp (x) : 0 < d.tilted r b x ↔ 0 < d.f x :=
    mul_pos_iff_of_pos_left (taper_pos _ _ _)
  refine ⟨fun x => mul_nonneg (taper_pos _ _ _).le (d.law.nonneg _),
    fun x hx => by simp [tilted,d.cube x hx],
    ((taper_cont r b).comp hc).measurable.mul d.box.meas,
    ⟨C,fun x => (mul_le_of_le_one_left (d.law.nonneg x) (taper_one r b _)).trans (hC x)⟩,?_⟩
  rw [show {x | 0 < d.tilted r b x} = {x | 0 < d.f x} by ext x; exact hp x]
  refine ⟨d.law.concave.1,?_⟩
  intro x hx y hy a c ha hc' hac
  have hm := d.law.concave.1 hx hy ha hc' hac
  have he (z) (hz : z ∈ {x | 0 < d.f x}) :
      Real.log (d.tilted r b z) = min 0 (b-r*d.W z) + Real.log (d.f z) := by
    rw [tilted,Real.log_mul (taper_pos _ _ _).ne' (show 0 < d.f z from hz).ne',
      taper,Real.log_exp]
  have hw : d.W (a • x + c • y) = a*d.W x + c*d.W y :=
    congrArg Prod.fst (d.combo x y a c hac)
  have h₀ : a * min 0 (b-r*d.W x) + c * min 0 (b-r*d.W y) ≤
      min 0 (b-r*d.W (a • x + c • y)) := by
    rw [hw]
    refine le_min (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (min_le_left _ _))
      (mul_nonpos_of_nonneg_of_nonpos hc' (min_le_left _ _))) ?_
    linarith only [mul_le_mul_of_nonneg_left (min_le_right 0 (b-r*d.W x)) ha,
      mul_le_mul_of_nonneg_left (min_le_right 0 (b-r*d.W y)) hc',
      congrArg (fun t => b*t) hac]
  simp only [he x hx,he y hy,he _ hm,smul_eq_mul]
  have h := d.law.concave.2 hx hy ha hc' hac
  simp only [smul_eq_mul] at h
  linarith only [h₀,h]

lemma slice : Slice (d.profile r b) :=
  project (pl_box _) (d.tilt_box r b) _

lemma endpoint {t : ℝ} (ht : ∀ x ∈ Q (d.n+1), x d.j = t → r*d.W x ≤ b) :
    d.profile r b t = Affinity.marginal d.f d.j t := by
  apply integral_congr_ae
  filter_upwards with y
  let x : V (d.n+1) := d.j.insertNth t y
  change taper r b (d.W x)*d.f x = d.f x
  by_cases hx : x ∈ Q (d.n+1)
  · rw [taper_eq.mpr (ht x hx (by simp [x])),one_mul]
  rw [d.cube _ hx,mul_zero]

lemma profile_test {q : ℝ → ℝ} (hq : Continuous q) (B : ℝ) (hb : ∀ t, |q t| ≤ B) :
    (∫ x, taper r b x.1 * q x.2 ∂M d.prob) = ∫ t, q t * d.profile r b t := by
  rw [d.eval (h := fun x => taper r b x.1 * q x.2)
    (((taper_cont r b).comp continuous_fst).mul (hq.comp continuous_snd)).measurable]
  refine Eq.trans ?_ (project_test (d.tilt_box r b) d.j hq B hb)
  apply integral_congr_ae
  filter_upwards with x
  simp only [pair,tilted]
  ring
end Data

def tent (a t : ℝ) := max 0 (1/16 - |t-a|)
lemma tent_cont (a : ℝ) : Continuous (tent a) := by unfold tent; fun_prop
lemma tent_bound (a t : ℝ) : |tent a t| ≤ 1 := by
  unfold tent
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith [abs_nonneg (t-a)])

lemma tent_pos {a : ℝ} (ha : |a| ≤ 1/2) : 0 < (∫ t, tent a t * line t) := by
  apply (integral_pos_iff_support_of_nonneg (fun t => mul_nonneg
    (show 0 ≤ tent a t from le_max_left _ _) (OneDim.line_nn _))
    (test_int (tent_cont a) 1 (tent_bound a) line_integrable)).mpr
  have sub : Ioo (a-1/16) (a+1/16) ⊆ Function.support (fun t => tent a t * line t) := by
    intro t ht
    have ht' : |t-a| < 1/16 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hs : |t| ≤ 1 := by linarith [abs_sub_abs_le_abs_sub t a]
    have hu : 0 < tent a t := lt_max_of_lt_right (sub_pos.mpr ht')
    exact (mul_pos hu (show 0 < line t by simp [line,hs])).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (measure_mono sub)

lemma test_order {a : ℝ} (ha : |a| ≤ 1/2) {p : ℝ → ℝ} (hi : Integrable p)
    {c : ℝ} (h : ∀ t, |t-a| < 1/16 → p t ≤ c) :
    (∫ t, tent a t * p t) ≤ (2*c)*(∫ t, tent a t * line t) := by
  rw [← integral_const_mul]
  apply integral_mono (test_int (tent_cont a) 1 (tent_bound a) hi)
    ((test_int (tent_cont a) 1 (tent_bound a) line_integrable).const_mul _)
  intro t
  change tent a t * p t ≤ 2*c*(tent a t * line t)
  by_cases ht : |t-a| < 1/16
  · have hs : |t| ≤ 1 := by linarith [abs_sub_abs_le_abs_sub t a]
    rw [line,ite_eq_left hs]
    linarith only [mul_le_mul_of_nonneg_left (h t ht) (show 0 ≤ tent a t from le_max_left _ _)]
  simp only [zero_mul,mul_zero,le_refl,tent,max_eq_left (sub_nonpos.mpr (not_lt.mp ht))]

end Diagonal.Parallel
