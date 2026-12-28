-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

/-! A log-concave profile weakly approaching a constant on three test
intervals cannot overshoot the constant near either endpoint. -/

lemma interpolate_right {x t z : ℝ} (hx : |x - (-1/2)| < 1/16)
    (ht : 3/4 ≤ t) (ht' : t ≤ 1) (hz : |z| < 1/16) :
    ∃ a c : ℝ, 0 ≤ a ∧ 1/5 ≤ c ∧ a+c=1 ∧ a*x+c*t=z := by
  rw [abs_lt] at hx hz
  have hp : 0 < t-x := by linarith
  refine ⟨(t-z)/(t-x),(z-x)/(t-x),div_nonneg (by linarith) hp.le,
    (le_div_iff₀ hp).mpr (by linarith),?_,?_⟩
  · field_simp; ring
  field_simp
  ring

lemma interpolate_both {x y t z : ℝ} (hx : |x - (-1/2)| < 1/16)
    (hy : |y - 1/2| < 1/16) (ht : 3/4 ≤ |t|) (ht' : |t| ≤ 1) (hz : |z| < 1/16) :
    ∃ w a c : ℝ, (w=x ∨ w=y) ∧ 0 ≤ a ∧ 1/5 ≤ c ∧ a+c=1 ∧ a*w+c*t=z := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht ht'
    exact ⟨x, (interpolate_right hx ht ht' hz).imp (fun _ H =>
      H.imp (fun _ K => ⟨Or.inl rfl,K⟩))⟩
  rw [abs_of_nonpos h] at ht ht'
  obtain ⟨a,c,ha,hc,hs,he⟩ := interpolate_right
    (x := -y) (by rw [show -y - -1 / 2 = -(y-1/2) by ring,abs_neg]; exact hy) ht ht' (z := -z)
      (by rwa [abs_neg])
  exact ⟨y,a,c,Or.inr rfl,ha,hc,hs,by linarith⟩

lemma middle {p : ℝ → ℝ} (hp : Slice p) {x y t z L G : ℝ} (hG : 0 < G)
    (hx : |x - (-1/2)| < 1/16) (hy : |y - 1/2| < 1/16)
    (ht : 3/4 ≤ |t|) (ht' : |t| ≤ 1) (hz : |z| < 1/16)
    (hx' : Real.exp (L-G) < p x) (hy' : Real.exp (L-G) < p y)
    (he : Real.exp (L+10*G) ≤ p t) : Real.exp (L+G) ≤ p z := by
  obtain ⟨w,a,c,hw,ha,hc,hs,rfl⟩ := interpolate_both hx hy ht ht' hz
  have hw' : Real.exp (L-G) < p w := hw.elim (by rintro rfl; exact hx') (by rintro rfl; exact hy')
  have hw₀ := (Real.exp_pos _).trans hw'
  have ht₀ := (Real.exp_pos _).trans_le he
  have hc' : 0 ≤ c := by linarith
  have h := hp.lc.2 hw₀ ht₀ ha hc' hs
  have h' := hp.lc.1 hw₀ ht₀ ha hc' hs
  simp only [smul_eq_mul,mem_ofPred_eq] at h h'
  apply (Real.le_log_iff_exp_le h').mp
  have h₁ := mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le hw₀).mpr hw'.le) ha
  have h₂ := mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le ht₀).mpr he) hc'
  linarith only [h₁,h₂,h,congrArg (fun t => t*L) hs,congrArg (fun t => t*G) hs,
    mul_le_mul_of_nonneg_right hc hG.le,hG]

def Averages (p : ℕ → ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ a : ℝ, |a| ≤ 1/2 → Tendsto (fun n => ∫ t, tent a t * p n t) atTop
    (𝓝 (q * (∫ t, tent a t * line t)))

lemma high_value {p : ℕ → ℝ → ℝ} {q c a : ℝ} (hp : ∀ n, Slice (p n))
    (ha : |a| ≤ 1/2) (hq : 2*c < q) (h : Averages p q) :
    ∀ᶠ n in atTop, ∃ t, |t-a| < 1/16 ∧ c < p n t := by
  have ht := (h a ha).eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hq (tent_pos ha)))
  filter_upwards [ht] with n hn
  by_contra! h'
  exact (not_lt_of_ge (test_order ha (hp n).int h')) hn

lemma no_peak {p : ℕ → ℝ → ℝ} {q : ℝ} (hp : ∀ n, Slice (p n))
    (hq : 0 < q) (hq' : q < 1) (h : Averages p q) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ᶠ n in atTop, ∀ t, 3/4 ≤ |t| → |t| ≤ 1 →
      2*p n t < 1-σ := by
  let L := Real.log (q/2)
  let G := (Real.log (1/2)-L)/16
  have hL : Real.exp L = q/2 := Real.exp_log (by positivity)
  have hh : L < Real.log (1/2) := Real.log_lt_log (by positivity) (by linarith)
  have hG : 0 < G := div_pos (sub_pos.mpr hh) (by norm_num)
  have h1 : 2 * Real.exp (L-G) < q := by
    linarith only [hL, Real.exp_lt_exp.mpr (sub_lt_self L hG)]
  have h2 : q < 2 * Real.exp (L+G) := by
    linarith only [hL, Real.exp_lt_exp.mpr (show L < L+G by linarith)]
  have h3 : Real.exp (L+10*G) < 1/2 := by
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mp (by unfold G; linarith)
  refine ⟨1 - 2 * Real.exp (L+10*G),by linarith,
    by linarith [Real.exp_pos (L+10*G)],?_⟩
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  filter_upwards [high_value hp (a := -1/2) (by norm_num) h1 h,
    high_value hp (a := 1/2) (by norm_num) h1 h,
    (h 0 h0).eventually (gt_mem_nhds (mul_lt_mul_of_pos_right h2 (tent_pos h0)))]
    with n hx hy hn
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  intro t ht ht'
  by_contra! h'
  have he : Real.exp (L+10*G) ≤ p n t := by linarith
  have hb := test_order h0 (p := fun z => -p n z) (hp n).int.neg (c := -Real.exp (L+G))
    (fun z hz => neg_le_neg (middle (hp n) hG hx hy ht ht' (by simpa using hz) hx' hy' he))
  simp only [mul_neg,integral_neg] at hb
  linarith only [hb,hn]

end Diagonal.Parallel
