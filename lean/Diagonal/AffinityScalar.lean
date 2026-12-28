-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityTrim
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}

/-- The parts of the supporting exponential representation of Lemma 2.1
used here, with the one-dimensional Prékopa consequence on open intervals. -/
structure Expansion (p : ℝ → ℝ) (A d : ℝ) where
  h : ℝ
  slope : ℝ
  u : ℝ → ℝ
  height : |h| ≤ A*d
  tilt : slope^2 ≤ A*d
  integrable : Integrable (fun x => line x * u x)
  residual : (∫ x, line x * u x) ≤ A*d
  bounds : ∀ x, |x| < 1 → 0 ≤ u x ∧ u x ≤ 1 ∧ u x * (1-|x|) ≤ A*d
  formula : ∀ x, |x| < 1 → 2 * p x = Real.exp (h + slope*x) * (1-u x)
  levels : ∀ σ : ℝ, 0 < σ → σ < 1 → Convex ℝ {x | |x| < 1 ∧ 1-σ ≤ 2*p x}

def MarginalExpansion (B : ℝ) : Prop :=
  ∃ A d₀ : ℝ, 0 < A ∧ 0 < d₀ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f →
      ∀ i, zi B f i ≤ d₀ → Nonempty (Expansion (marginal f i) A (zi B f i))

variable {B κ : ℝ}

theorem zi_bounds (h : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B) {f : Density n}
    (hf : IsLaw f) (ho : OnCube f) (i : Fin n) :
    0 ≤ zi B f i ∧ zi B f i ≤ z B f := by
  have hn : ∀ j, 0 ≤ zi B f j := by
    intro j
    unfold zi
    nlinarith [h f hf ho j, sq_nonneg (mean f j)]
  exact ⟨hn i, Finset.single_le_sum (f := zi B f) (fun j _ => hn j) (Finset.mem_univ i)⟩

namespace Expansion
variable {p : ℝ → ℝ} {A d σ : ℝ} (E : Expansion p A d)

theorem exp_close (hs : 0 < σ) (hs1 : σ ≤ 1) (hd : A*d ≤ (σ/16)^2)
    {x : ℝ} (hx : |x| < 1) : |Real.exp (E.h + E.slope*x) - 1| ≤ σ/4 := by
  have h1 : |E.slope| ≤ σ/16 := by nlinarith [E.tilt, sq_abs E.slope]
  have h2 : |E.h + E.slope*x| ≤ σ/8 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul]
    nlinarith [E.height, mul_le_of_le_one_right (abs_nonneg E.slope) hx.le]
  exact (Real.abs_exp_sub_one_le (by linarith : |E.h + E.slope*x| ≤ 1)).trans (by linarith)

include E in
theorem core (hs : 0 < σ) (hs1 : σ < 1) (hd : A*d ≤ (σ/16)^2)
    {x : ℝ} (hx : |x| < 1 - 4*A/σ*d) : 1-σ ≤ 2*p x := by
  have h0 : 0 ≤ A*d := (abs_nonneg _).trans E.height
  have hx' : |x| < 1 := by
    have hh : 0 ≤ 4*A/σ*d := by rw [div_mul_eq_mul_div, mul_assoc]; positivity
    linarith
  have h1 := (E.bounds x hx').2.2
  have h2 : E.u x ≤ σ/4 := by
    rw [div_mul_eq_mul_div] at hx
    have h3 : 4*A*d < (1-|x|)*σ := (div_lt_iff₀ hs).mp (by linarith)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx')
    linarith
  rw [E.formula x hx']
  have h3 := (abs_le.mp (E.exp_close hs hs1.le hd hx')).1
  nlinarith [mul_le_mul (show 1-σ/4 ≤ Real.exp (E.h + E.slope*x) by linarith)
    (show 1-σ/4 ≤ 1-E.u x by linarith) (by linarith) (Real.exp_pos _).le]

include E in
theorem interval (hs : 0 < σ) (hs1 : σ < 1) (hd : A*d ≤ (σ/16)^2)
    (ht : 4*A/σ*d < 1) :
    ∃ c l : ℝ, |c| ≤ l ∧ l < 1 ∧ l ≤ 4*A/σ*d ∧
      (∀ᵐ x, |x| ≤ 1 → (x ∈ Icc (c-(1-l)) (c+(1-l)) ↔ 1-σ ≤ 2*p x)) := by
  let S := {x : ℝ | |x| < 1 ∧ 1-σ ≤ 2*p x}
  let r := 1-4*A/σ*d
  have hr : 0 < r := sub_pos.mpr ht
  have hc : Convex ℝ S := E.levels σ hs hs1
  have hb : closure S ⊆ Icc (-1) 1 := closure_minimal
    (fun x hx => abs_le.mp hx.1.le) isClosed_Icc
  have hcore : Ioo (-r) r ⊆ S := by
    intro x hx
    have hx' := abs_lt.mpr hx
    have h0 : 0 ≤ A*d := (abs_nonneg _).trans E.height
    have hr1 : r ≤ 1 := sub_le_self _ (by rw [div_mul_eq_mul_div, mul_assoc]; positivity)
    exact ⟨hx'.trans_le hr1,E.core hs hs1 hd hx'⟩
  have hh : Icc (-r) r ⊆ closure S := by
    rw [← closure_Ioo (by linarith : -r ≠ r)]
    exact closure_mono hcore
  have ha : IsCompact (closure S) := isCompact_Icc.of_isClosed_subset isClosed_closure hb
  let a := sInf (closure S)
  let b := sSup (closure S)
  have he : closure S = Icc a b :=
    eq_Icc_of_connected_compact (hc.closure.isConnected ⟨0,hh (by constructor <;> linarith)⟩) ha
  rw [he] at hh hb
  have h1 : a ≤ -r := (hh (left_mem_Icc.mpr (by linarith))).1
  have h2 : r ≤ b := (hh (right_mem_Icc.mpr (by linarith))).2
  have h3 : -1 ≤ a := (hb (left_mem_Icc.mpr (by linarith))).1
  have h4 : b ≤ 1 := (hb (right_mem_Icc.mpr (by linarith))).2
  refine ⟨(a+b)/2,1-(b-a)/2,abs_le.mpr ⟨by linarith,by linarith⟩,
    by linarith, by unfold r at h1 h2; linarith,?_⟩
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ frontier S :=
    ae_iff.mpr (by simpa using hc.addHaar_frontier (volume : Measure ℝ))
  filter_upwards [hnull, volume.ae_ne (1:ℝ), volume.ae_ne (-1:ℝ)] with x hx hx1 hx2
  intro hx'
  rw [show (a+b)/2 - (1-(1-(b-a)/2)) = a by ring,
    show (a+b)/2 + (1-(1-(b-a)/2)) = b by ring, ← he]
  constructor
  · intro hu
    have hm : x ∈ interior S := Classical.byContradiction fun hn => hx ⟨hu,hn⟩
    exact (show x ∈ S from interior_subset hm).2
  intro hu
  apply subset_closure
  rw [abs_le] at hx'
  exact ⟨abs_lt.mpr ⟨lt_of_le_of_ne hx'.1 hx2.symm,lt_of_le_of_ne hx'.2 hx1⟩,hu⟩

end Expansion


theorem thin_boxes (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) : ThinBoxes B := by
  obtain ⟨A,d₀,hA,hd₀,he⟩ := hm
  intro σ hσ hσ1 t ht
  let K := 4*A/σ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min d₀ (min ((σ/16)^2/A) (min (1/2) t/K)), by positivity, ?_⟩
  intro m f hf hc hz
  have h1 := hz.trans (min_le_left _ _)
  have h2 := (le_div_iff₀' hA).mp (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := (le_div_iff₀' hK).mp (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h : ∀ i, ∃ c l : ℝ, |c| ≤ l ∧ l < 1 ∧ l ≤ K * zi B f i ∧
      (∀ᵐ x, |x| ≤ 1 → (x ∈ Icc (c-(1-l)) (c+(1-l)) ↔ 1-σ ≤ 2*marginal f i x)) := by
    intro i
    have hi := (zi_bounds hs hk hb hf hc i).2
    obtain ⟨E⟩ := he f hf hc i (hi.trans h1)
    exact E.interval hσ hσ1 ((mul_le_mul_of_nonneg_left hi hA.le).trans h2)
      (((mul_le_mul_of_nonneg_left hi hK.le).trans
        (h3.trans (min_le_left _ _))).trans_lt (by norm_num))
  choose c l hcl using h
  let P : Box (m+1) := ⟨l,c,fun i => (hcl i).1, fun i => (hcl i).2.1⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · refine le_trans ?_ (h3.trans (min_le_right _ _))
    unfold z
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcl i).2.2.1
  · intro i
    filter_upwards [(hcl i).2.2.2] with x hx
    intro ht
    exact le_of_not_ge fun hge => ht.2 ((hx (abs_le.mpr ht.1)).mpr hge)
  intro i
  filter_upwards [(hcl i).2.2.2] with x hx
  intro hx'
  have hx1 : |x| ≤ 1 := by
    obtain ⟨ha,hb'⟩ := abs_le.mp ((P.mem_keep i x).mp hx')
    have hh := abs_le.mp (P.le i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (hx hx1).mp hx'


theorem Expansion.variance {f : Density (n+1)} {i : Fin (n+1)} {A d : ℝ}
    (E : Expansion (marginal f i) A d) (hd : A*d ≤ (1/16)^2) :
    vMarg f i ≤ 34*A*d := by
  have h0 : 0 ≤ A*d := (abs_nonneg _).trans E.height
  have hn (x : ℝ) : 0 ≤ line x := by unfold line; split <;> norm_num
  have h1 := line_integrable.const_mul (32*A*d)
  have h2 := E.integrable.const_mul 2
  refine le_trans (integral_mono_of_nonneg
    (Eventually.of_forall fun t => mul_nonneg (hn t) (sq_nonneg (shift f i t))) (h1.add h2) ?_) ?_
  · filter_upwards [volume.ae_ne (1:ℝ), volume.ae_ne (-1:ℝ)] with x hx1 hx2
    simp only [Pi.add_apply]
    by_cases hx : |x| ≤ 1
    · have hx' : |x| < 1 := by
        rw [abs_le] at hx
        exact abs_lt.mpr ⟨lt_of_le_of_ne hx.1 hx2.symm,lt_of_le_of_ne hx.2 hx1⟩
      obtain ⟨hu,hv,_⟩ := E.bounds x hx'
      have ha : |E.h|^2 ≤ A*d := by nlinarith [E.height, abs_nonneg E.h]
      have hb : |E.slope*x|^2 ≤ A*d := by
        rw [sq_abs, mul_pow]
        have hs : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
        exact (mul_le_of_le_one_right (sq_nonneg _) hs).trans E.tilt
      have hc : |E.h + E.slope*x|^2 ≤ 4*(A*d) := by
        rw [sq_abs] at ha hb ⊢
        linarith only [ha,hb,sq_nonneg (E.h - E.slope*x)]
      have hf := Real.abs_exp_sub_one_le (show |E.h + E.slope*x| ≤ 1 by nlinarith)
      have he : |shift f i x| ≤ 2 * |E.h + E.slope*x| + E.u x := by
        rw [shift, E.formula x hx', show Real.exp (E.h + E.slope*x)*(1-E.u x)-1 =
          (Real.exp (E.h + E.slope*x)-1)*(1-E.u x) - E.u x by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hv), abs_of_nonneg hu]
        linarith only [hf, mul_le_of_le_one_right (abs_nonneg (Real.exp (E.h + E.slope*x)-1))
          (show 1-E.u x ≤ 1 by linarith)]
      have hs : shift f i x ^ 2 ≤ 32*A*d + 2*E.u x := by
        have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
        rw [sq_abs] at ht
        linarith only [ht, hc, sq_nonneg (2 * |E.h + E.slope*x| - E.u x),
          mul_le_of_le_one_right hu hv]
      linarith only [mul_le_mul_of_nonneg_left hs (hn x)]
    simp [line,hx]
  simp only [Pi.add_apply, integral_add h1 h2, integral_const_mul, line_mass, mul_one]
  linarith only [E.residual]

theorem variance_control (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → z B f ≤ d →
      (∑ i, vMarg f i) ≤ C * z B f := by
  obtain ⟨A,d₀,hA,hd₀,he⟩ := hm
  refine ⟨min d₀ ((1/16)^2 / A),34*A,by positivity,by positivity,?_⟩
  intro m f hf ho hz
  unfold z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (zi_bounds hs hk hb hf ho i).2.trans hz
  obtain ⟨E⟩ := he f hf ho i (hi.trans (min_le_left _ _))
  exact E.variance ((le_div_iff₀' hA).mp (hi.trans (min_le_right _ _)))

/-- First estimate of Lemma 5.2, with its little-o quantified before n. -/
def MeanControl (B : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      (∑ i, meanDrift f i) ≤ η * z B f

theorem diffuse_of_mean (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B) (hm : MarginalExpansion B)
    (hd : MeanControl B) : Diffuse B := by
  intro η hη
  obtain ⟨s,h0,h1⟩ := hd η hη
  obtain ⟨d,C,h2,h3,h4⟩ := variance_control hs hk hb hm
  refine ⟨min s d,C,by positivity,h3,?_⟩
  intro m f hf ho hu
  exact ⟨h1 f hf ho (hu.mono (min_le_left _ _)),h4 f hf ho (hu.1.trans (min_le_right _ _))⟩

end Affinity
end Diagonal

