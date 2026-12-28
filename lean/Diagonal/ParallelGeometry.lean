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

namespace Data
variable (d : Data)

lemma dev_bounds (hz : Z d.f ≤ 1/4) :
    1/2 ≤ d.u ∧ d.u ≤ 1 ∧ 1/2 ≤ d.v ∧ d.v ≤ 1 ∧ d.v-d.u ≤ Z d.f := by
  have hi := d.deficit d.i
  have hj := d.deficit d.j
  rw [← dev_sq d.law] at hi hj
  change 0 ≤ 1 - 3 * d.u ^ 2 ∧ 1 - 3 * d.u ^ 2 ≤ Z d.f at hi
  change 0 ≤ 1 - 3 * d.v ^ 2 ∧ 1 - 3 * d.v ^ 2 ≤ Z d.f at hj
  have hu : 1/2 ≤ d.u := by nlinarith [d.upos]
  have hv : 1/2 ≤ d.v := by nlinarith [d.vpos]
  refine ⟨hu,by nlinarith,hv,by nlinarith,?_⟩
  by_cases h : d.v ≤ d.u
  · exact (sub_nonpos.mpr h).trans d.nonneg
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ d.v+d.u by linarith)
    (show 0 ≤ d.v-d.u by linarith), d.nonneg]

lemma slope_bounds (hz : Z d.f ≤ 1/4) :
    |d.slope| ≤ 2 ∧ 1-|d.slope| ≤ 1-d.g+2*Z d.f ∧ |d.offset| ≤ 3*Real.sqrt (Z d.f) := by
  obtain ⟨_,hu,hv,_,hd⟩ := d.dev_bounds hz
  have h₁ : |d.slope| ≤ 2 := by
    rw [d.slope_abs,div_le_iff₀ d.vpos]
    linarith [mul_le_of_le_one_left d.upos.le d.ghigh]
  refine ⟨h₁,?_,?_⟩
  · rw [d.slope_abs]
    have hg : 0 ≤ d.g := by linarith [d.glow]
    have h₂ := (mul_le_mul_of_nonneg_left hd hg).trans
      (mul_le_of_le_one_left d.nonneg d.ghigh)
    have h₃ : d.g-2*Z d.f ≤ d.g*d.u/d.v := by
      rw [le_div_iff₀ d.vpos]
      linarith only [h₂,mul_le_mul_of_nonneg_left hv d.nonneg]
    linarith
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [d.mean_small d.i,mul_le_mul h₁ (d.mean_small d.j) (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 2)]

lemma bend : 1-d.g ≤ d.s/4 := by
  have h := mul_le_mul_of_nonneg_left (show 19/10 ≤ 1 + d.g by linarith [d.glow])
    (sub_nonneg.mpr d.ghigh)
  nlinarith [d.angle_sq,mul_le_mul_of_nonneg_left d.small d.spos.le,d.spos]

lemma bend_small : 1-d.g ≤ d.s^2 := by
  nlinarith [d.angle_sq,d.glow,d.ghigh]

/-- The free choice of the endpoint implements simultaneous reflection,
without changing the reference measure in the limiting pair. -/
lemma cap {r c b : ℝ} (hr : |r| = 1) (hb : 0 < b) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hz : Z d.f ≤ 1/4)
    (h : 1 - d.g + 2*Z d.f + 2*c*d.s - r*(d.sign*d.offset) ≤ b/2*d.s) :
    ∃ t, 3/4 ≤ |t| ∧ |t| ≤ 1-c*d.s ∧
      ∀ x ∈ Q (d.n+1), x d.j = t → r*d.W x ≤ b := by
  have h₁ : 3/4 ≤ 1 - c*d.s := by
    nlinarith [mul_le_mul hc' d.small d.spos.le (by norm_num : (0:ℝ) ≤ 1/4)]
  let w := r*d.sign*d.slope
  obtain ⟨e,he,he'⟩ : ∃ e : ℝ, |e| = 1 ∧ w*e = |d.slope| := by
    have hw : |w| = |d.slope| := by simp [w,abs_mul,hr,d.sign_abs]
    rcases le_total 0 w with h|h
    · exact ⟨1,abs_one,by rwa [mul_one,← abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by rwa [mul_neg_one,← abs_of_nonpos h]⟩
  have ht : |e*(1-c*d.s)| = 1-c*d.s := by
    rw [abs_mul,he,one_mul,abs_of_nonneg (by linarith)]
  refine ⟨e*(1-c*d.s),h₁.trans_eq ht.symm,ht.le,?_⟩
  intro x hx hx'
  rw [W_eq,hx',← mul_div_assoc,div_le_iff₀ (mul_pos d.upos d.spos)]
  have hu := (d.dev_bounds hz).1
  obtain ⟨ha,hd,_⟩ := d.slope_bounds hz
  have hxi : r*d.sign*x d.i ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,hr,d.sign_abs,one_mul,one_mul]
    exact hx d.i
  have ht' : r * (d.sign * (x d.i - d.slope*(e*(1-c*d.s))-d.offset)) =
      r*d.sign*x d.i - |d.slope| * (1-c*d.s) - r*(d.sign*d.offset) := by
    rw [← he']
    unfold w
    ring
  rw [ht']
  linarith only [hxi,h,hd,mul_le_mul_of_nonneg_right ha (mul_pos hc d.spos).le,
    mul_le_mul_of_nonneg_left hu (mul_pos hb d.spos).le]
end Data

def Endpoint (D : ℕ → Data) (r b : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ t, 3/4 ≤ |t| ∧ |t| ≤ 1-c*(D n).s ∧
    ∀ x ∈ Q ((D n).n+1), x (D n).j = t → r*(D n).W x ≤ b

namespace Failure
variable {D : ℕ → Data} (h : Failure D)
include h

lemma endpoint_zero (hs : Tendsto (fun n => (D n).s) atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) : Endpoint D 1 b := by
  let c := min (1/8) (b/32)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := (min_le_left _ _).trans (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [h.trace.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    h.small.eventually (gt_mem_nhds (show 0 < b/16 by positivity)),
    hs.eventually (gt_mem_nhds (show 0 < b/8 by positivity))] with n hz hq hs'
  apply (D n).cap abs_one hb hc hc' hz.le
  have hq' := (div_lt_iff₀ (D n).spos).mp hq
  linarith only [(D n).sign_ok,(D n).bend_small,hq',
    mul_le_mul_of_nonneg_right (show c ≤ b/32 from min_le_right _ _) (D n).spos.le,
    mul_le_mul_of_nonneg_right hs'.le (D n).spos.le,mul_pos hb (D n).spos]

lemma endpoint_pos {s : ℝ} (hs : Tendsto (fun n => (D n).s) atTop (𝓝 s))
    (hs' : 0 < s) {r : ℝ} (hr : |r| = 1) : Endpoint D r (3/4) := by
  refine ⟨1/128,by norm_num,?_⟩
  have ht := h.trace.sqrt
  rw [Real.sqrt_zero] at ht
  filter_upwards [h.trace.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    h.small.eventually (gt_mem_nhds (show (0:ℝ) < 1/128 by norm_num)),
    hs.eventually (lt_mem_nhds (half_lt_self hs')),
    ht.eventually (gt_mem_nhds (show 0 < s/128 by positivity))] with n hz hq hs₁ hs₂
  apply (D n).cap hr (by norm_num) (by norm_num) (by norm_num) hz.le
  have hq' := (div_lt_iff₀ (D n).spos).mp hq
  have hv := neg_le_abs (r*((D n).sign*(D n).offset))
  rw [abs_mul,hr,one_mul,abs_mul,(D n).sign_abs,one_mul] at hv
  linarith only [hv,((D n).slope_bounds hz.le).2.2,(D n).bend,hq',hs₁,hs₂,hs']
end Failure

end Diagonal.Parallel
