-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelShift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

namespace Direct

variable {P : Prob} {h t v : ℝ}

lemma Valid.combo (ht : Valid h t) (hv : Valid h v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) : Valid h (a*t+b*v) := by
  unfold Valid at *
  rw [abs_le] at *
  exact (convex_Icc _ _) ht hv ha hb hs

/-- At two equal cumulative heights the inequalities for F and G
give equality at every interpolated point. -/
lemma Limit.same (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t) (hv : Valid h v)
    {r z u a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (he : avg P F h r z t = avg P F h r u v) :
    avg P F h r z t = avg P F h r (a*z+b*u) (a*t+b*v) := by
  have aux {w : ℝ → ℝ} (hw : Weight w) (he' : avg P w h r z t = avg P w h r u v) :
      avg P w h r z t ≤ avg P w h r (a*z+b*u) (a*t+b*v) := by
    by_cases hf : 0 < avg P w h r z t
    · have H' := H.mix hw hh hh' r z t u v a b ha hb hs hf (hf.trans_eq he')
      rwa [← he',← add_mul,hs,one_mul,Real.exp_log hf] at H'
    exact (not_lt.mp hf).trans (integral_nonneg (fun _ => (ker_bound hw hh hh' _ _ _ _).1))
  apply le_antisymm (aux F_weight he)
  have hl := aux G_weight (by rw [H.compl hh hh' ht,H.compl hh hh' hv,he])
  rw [H.compl hh hh' ht,H.compl hh hh' (ht.combo hv ha hb hs)] at hl
  linarith only [hl]

lemma Limit.mean_combo (H : Limit P) (hh : 0 < h) (hh' : h ≤ 1) (ht : Valid h t)
    (hv : Valid h v) (r : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    slopeMean P h r (a*t+b*v) = a*slopeMean P h r t+b*slopeMean P h r v := by
  obtain ⟨d,hd,he⟩ := H.move hh hh' ht hv r
  have h1 := H.shift_limit hh hh' ht r 0
  have hx (z : ℝ) : avg P F h r z t = avg P F h r (z+b*d) (a*t+b*v) := by
    rw [show z+b*d = a*z+b*(z+d) by linarith only [congrArg (fun u => u*z) hs]]
    exact H.same hh hh' ht hv ha hb hs (he z)
  simp only [add_zero,mul_zero,hx] at h1
  have hh₁ := tendsto_nhds_unique h1
    (H.shift_limit hh hh' (ht.combo hv ha hb hs) r (b*d))
  linarith only [hh₁,congrArg (fun x => b*x) hd,congrArg (fun x => x*slopeMean P h r t) hs]

lemma Limit.mean_affine (H : Limit P) (hh : 0 < h) (hh' : h < 1) (r : ℝ) :
    ∃ A B : ℝ, ∀ t, Valid h t → slopeMean P h r t = A+B*t := by
  let s := 1-h
  have hs : 0 < s := sub_pos.mpr hh'
  let f := slopeMean P h r
  refine ⟨(f (-s)+f s)/2,(f s-f (-s))/(2*s),?_⟩
  intro t ht
  have ht' : |t| ≤ s := ht
  rw [abs_le] at ht'
  let a := (s-t)/(2*s)
  let b := (s+t)/(2*s)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hc : a+b=1 := by unfold a b; field_simp; ring
  have hd : a*(-s)+b*s=t := by unfold a b; field_simp; ring
  have hu : Valid h s := (abs_of_pos hs).le
  have hv : Valid h (-s) := (abs_neg _).le.trans hu
  have hm := H.mean_combo hh hh'.le hv hu r ha hb hc
  rw [hd] at hm
  rw [hm]
  unfold f a b
  field_simp
  ring

end Direct
end Diagonal.Parallel
