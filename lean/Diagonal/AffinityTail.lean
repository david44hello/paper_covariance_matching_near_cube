-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.AffinityCore
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal
namespace Affinity

variable {n : ℕ}


theorem coord_le {u : V n} (hu : N u ≤ 1) (i : Fin n) : |u i| ≤ 1 := by
  refine le_trans ?_ hu
  rw [N, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem direction (v : V n) : ∃ u : V n, N u ≤ 1 ∧ L u v = N v := by
  have h : N v ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : N v = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [N]
    · simp [L, hz]
  refine ⟨fun j => v j / N v, ?_, ?_⟩
  · change Real.sqrt (∑ j, (v j / N v)^2) ≤ 1
    simp only [div_pow, ← Finset.sum_div]
    rw [← h, div_self (pow_ne_zero _ hz), Real.sqrt_one]
  · simp only [L, div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
    rw [← h, sq, mul_div_cancel_right₀ _ hz]

theorem L_le {u : V n} (hu : N u ≤ 1) (v : V n) : L u v ≤ N v :=
  (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu)

theorem L_int {f : Density n} (hf : IsLaw f) (hc : OnCube f) (u : V n) :
    Integrable (fun y => L u y * f y) ∧ (∫ y, L u y * f y) = L u (mean f) := by
  have hm (i : Fin n) : Integrable (fun y => y i * f y) := by
    simpa using moment_int hf hc i 1
  simp only [L, Finset.sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ fun i _ => (hm i).const_mul _, ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hm i).const_mul (u i))]
  simp only [mean, integral_const_mul]

theorem L_split (i : Fin (n+1)) (u : V (n+1)) (t : ℝ) (y : V n) :
    L u (i.insertNth t y) = u i * t + L (i.removeNth u) y := by
  unfold L
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth]

theorem score_split_coord (i : Fin (n+1)) (t : ℝ) (y : V n) :
    score (i.insertNth t y) = (3 * t ^ 2 - 1) + score y := by
  unfold score
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem N_remove {u : V (n+1)} (hu : N u ≤ 1) (i : Fin (n+1)) : N (i.removeNth u) ≤ 1 := by
  refine le_trans ?_ hu
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_succAbove (fun j => u j ^ 2) i]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A bounded test suffices for all centroid sizes. -/
theorem bounded_test (w : ℝ) (hw : 0 ≤ w) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 3 ∧ 1 + 3/2*w^2 ≤ Real.exp (a*w - a^2/6) := by
  rcases le_total w 1 with h | h
  · refine ⟨3*w, by positivity, by linarith, ?_⟩
    exact le_trans (by linarith : 1 + 3/2*w^2 ≤ 3*w*w - (3*w)^2/6 + 1)
      (Real.add_one_le_exp _)
  refine ⟨3, by norm_num, le_rfl, ?_⟩
  let x := (3/2 : ℝ) * (w-1)
  have hx : 0 ≤ x := by unfold x; linarith
  have he : (5/2:ℝ) * (x+1)^2 ≤ Real.exp (3*w - 3^2/6) := by
    rw [show (3*w - 3^2/6) = (3/2) + (x+x) by unfold x; ring, Real.exp_add, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (3/2)])
      (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) _) (sq_nonneg _) (Real.exp_pos _).le
  refine le_trans ?_ he
  unfold x
  nlinarith [sq_nonneg (w-1)]

theorem exp_budget {r w e : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ 3 → r * Real.exp (a*w) ≤ (1+e) * Real.exp (a^2/6)) :
    2*r + 3*r*w^2 ≤ 2*(1+e) := by
  obtain ⟨a,h0,h3,ha⟩ := bounded_test w hw
  have hh := mul_le_mul_of_nonneg_left ha hr
  rw [Real.exp_sub, ← mul_div_assoc] at hh
  linarith only [hh, (div_le_iff₀ (Real.exp_pos _)).mpr (h a h0 h3)]

theorem section_gap {κ σ r w : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) (hσ : 0 ≤ σ) (hr : r ≤ 1-σ)
    (h : 2*r + 3*r*w^2 ≤ 2*(1+κ*σ/6)) :
    2*r + (3-κ)*r*w^2 ≤ 2-κ*σ/3 := by
  linarith only [mul_le_mul_of_nonneg_left hr hk.le,
      mul_le_mul_of_nonneg_left h (show 0 ≤ 3-κ by linarith),
      mul_nonneg (sq_nonneg κ) hσ]


theorem restrict_law {f g : Density n} {S : Set (V n)} {b : ℝ} (hf : IsLaw f)
    (hs : IsClosed S) (hv : Convex ℝ S) (hb : 0 < b)
    (hi : ∀ y ∈ S, g y = b * f y) (ho : ∀ y ∉ S, g y = 0) (hm : (∫ y, g y) = 1) :
    IsLaw g := by
  have hn : ∀ y, 0 ≤ g y := by
    intro y
    by_cases hy : y ∈ S
    · rw [hi y hy]; exact mul_nonneg hb.le (hf.nonneg _)
    rw [ho y hy]
  have pos : ∀ y, 0 < g y ↔ y ∈ S ∧ 0 < f y := by
    intro y
    by_cases hy : y ∈ S
    · simp [hi y hy, hy, mul_pos_iff_of_pos_left hb]
    simp [ho y hy, hy]
  have hc : Convex ℝ {y | 0 < g y} := by
    intro x hx y hy a d ha hd h
    obtain ⟨hx1,hx2⟩ := (pos _).mp hx
    obtain ⟨hy1,hy2⟩ := (pos _).mp hy
    exact (pos _).mpr ⟨hv hx1 hy1 ha hd h, hf.concave.1 hx2 hy2 ha hd h⟩
  refine ⟨hn,hm,?_,hc,?_⟩
  · intro x c hx
    have hc0 := lt_of_le_of_lt (hn x) hx
    by_cases hx' : x ∈ S
    · rw [hi _ hx'] at hx
      filter_upwards [hf.upper x _ ((lt_div_iff₀' hb).mpr hx)] with y hy
      by_cases hy' : y ∈ S
      · rw [hi _ hy']; exact (lt_div_iff₀' hb).mp hy
      rw [ho _ hy']; exact hc0
    filter_upwards [hs.isOpen_compl.mem_nhds hx'] with y hy
    rw [ho _ hy]; exact hc0
  · intro x hx y hy a d ha hd h
    obtain ⟨hx1,hx2⟩ := (pos _).mp hx
    obtain ⟨hy1,hy2⟩ := (pos _).mp hy
    obtain ⟨hz1,hz2⟩ := (pos _).mp (hc hx hy ha hd h)
    dsimp only
    rw [hi _ hx1, hi _ hy1, hi _ hz1, Real.log_mul hb.ne' hx2.ne', Real.log_mul hb.ne' hy2.ne',
      Real.log_mul hb.ne' hz2.ne']
    have hl := hf.concave.2 hx2 hy2 ha hd h
    simp only [smul_eq_mul] at hl ⊢
    linarith only [hl, congrArg (fun z => z * Real.log b) h]

/-- The §4 estimate, with a uniform error on the ball of radius three.
The marginal is Lebesgue-normalized, hence the factor two. -/
def MomentBound (F : Density n) (e : ℝ) : Prop :=
  ∀ u : V n, N u ≤ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ 3 →
    Integrable (fun y => Real.exp (a * L u y) * F y) ∧
    2 * (∫ y, Real.exp (a * L u y) * F y) ≤ (1+e) * Real.exp (a^2/6)

def SectionMGF (B ρ : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∀ i, ∀ᵐ t, MomentBound (sectionAt f i t) e

theorem jensen_restricted {F g : Density n} {e p : ℝ} (h : MomentBound F e)
    (hg : IsLaw g) (ho : OnCube g) (hp : 0 < p) (hdom : ∀ y, p * g y ≤ F y) :
    2*(2*p) + 3*(2*p)*meanNorm g ^ 2 ≤ 2*(1+e) := by
  obtain ⟨u,hu,he⟩ := direction (mean g)
  change L u (mean g) = meanNorm g at he
  apply exp_budget (w := meanNorm g) (by positivity) (Real.sqrt_nonneg _)
  intro a ha ha3
  obtain ⟨hi,hh⟩ := h u hu a ha ha3
  let b := a * meanNorm g
  let M := p * Real.exp b
  let W := fun y => M * ((1-b)*g y + a * (L u y * g y))
  have hl := L_int hg ho u
  have hw : Integrable (fun y => (1-b)*g y + a * (L u y * g y)) :=
    (hg.integrable.const_mul _).add (hl.1.const_mul _)
  have hw' : (∫ y, W y) = M := by
    unfold W
    rw [integral_const_mul, integral_add (hg.integrable.const_mul _) (hl.1.const_mul _),
      integral_const_mul, integral_const_mul, hg.mass, hl.2, he]
    unfold b
    ring
  have hpoint : ∀ y, W y ≤ Real.exp (a * L u y) * F y := by
    intro y
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * L u y - b))
      (Real.exp_pos b).le
    rw [← Real.exp_add, show b + (a * L u y - b) = a * L u y by ring] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hdom y) (Real.exp_pos _).le)
    unfold W M
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hp.le (hg.nonneg y))]
  have hw2 := integral_mono (hw.const_mul M) hi hpoint
  change (∫ y, W y) ≤ _ at hw2
  rw [hw'] at hw2
  unfold M b at hw2
  linarith only [hw2, hh]


namespace Box

variable (P : Box n)

def keep (i : Fin n) := Icc (P.center i - (1 - P.l i)) (P.center i + (1 - P.l i))
def band (i : Fin n) := Icc (-1 : ℝ) 1 \ P.keep i
def prior (i : Fin n) := {x : V n | ∀ j < i, x j ∈ P.keep j}
def piece (i : Fin n) := {x : V n | x i ∈ P.band i ∧ x ∈ P.prior i}

theorem mem_keep (i : Fin n) (t : ℝ) : t ∈ P.keep i ↔ |t - P.center i| ≤ 1 - P.l i := by
  rw [keep, mem_Icc, abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem mem_region (x : V n) : x ∈ P.region ↔ ∀ i, x i ∈ P.keep i := by
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    rw [P.mem_keep, T, add_sub_cancel_left, abs_mul, abs_of_pos (sub_pos.mpr (P.lt i))]
    exact mul_le_of_le_one_right (sub_pos.mpr (P.lt i)).le (hy i)
  intro hx
  refine ⟨fun i => (x i - P.center i) / (1 - P.l i), ?_, ?_⟩
  · intro i
    have h := sub_pos.mpr (P.lt i)
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
    exact (P.mem_keep _ _).mp (hx i)
  · ext i
    rw [T, mul_div_cancel₀ _ (sub_pos.mpr (P.lt i)).ne']
    ring

theorem prior_closed (i : Fin n) : IsClosed (P.prior i) := by
  unfold prior
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_Icc.preimage (continuous_apply j)

theorem piece_meas (i : Fin n) : MeasurableSet (P.piece i) :=
  ((measurableSet_Icc.diff measurableSet_Icc).preimage (measurable_pi_apply i)).inter
    (P.prior_closed i).measurableSet

theorem band_vol (i : Fin n) : volume.real (P.band i) = 2 * P.l i := by
  have h : P.keep i ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨h1,h2⟩ := hx
    obtain ⟨h3,h4⟩ := abs_le.mp (P.le i)
    exact ⟨by linarith, by linarith⟩
  rw [band, measureReal_sdiff (μ := volume) h measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num), keep,
    Real.volume_real_Icc_of_le (by linarith [P.lt i])]
  ring

theorem first_piece {x : V n} (hx : x ∈ Q n) (hp : x ∉ P.region) :
    ∃! i, x ∈ P.piece i := by
  classical
  let s := Finset.univ.filter (fun i => x i ∉ P.keep i)
  have hs : s.Nonempty := by
    rw [P.mem_region, not_forall] at hp
    simpa [s, Finset.Nonempty] using hp
  let i := s.min' hs
  have hi := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have minimal : ∀ j, x j ∉ P.keep j → i ≤ j :=
    fun j hj => s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
  refine ⟨i, ⟨⟨abs_le.mp (hx i),hi⟩, fun j hj => Classical.byContradiction fun h =>
    (not_le.mpr hj) (minimal j h)⟩, ?_⟩
  intro j hj
  exact le_antisymm (le_of_not_gt fun h => hi (hj.2 i h)) (minimal j hj.1.2)

theorem pieces_sum {F : Density n} (hi : Integrable F) (ho : OnCube F) :
    (∫ x in P.regionᶜ, F x) = ∑ i, ∫ x, (P.piece i).indicator F x := by
  have he : (P.regionᶜ).indicator F = fun x => ∑ i, (P.piece i).indicator F x := by
    ext x
    by_cases hx : x ∈ Q n
    · by_cases hp : x ∈ P.region
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hp)]
        symm
        exact Finset.sum_eq_zero fun i _ =>
          indicator_of_notMem (fun h : x ∈ P.piece i => h.1.2 ((P.mem_region _).mp hp i)) _
      obtain ⟨i,hi,hu⟩ := P.first_piece hx hp
      rw [indicator_of_mem (show x ∈ P.regionᶜ from hp), Finset.sum_eq_single i, indicator_of_mem hi]
      · exact fun j _ hj => indicator_of_notMem (fun h => hj (hu j h)) _
      simp
    simp [indicator, ho x hx]
  rw [← integral_indicator P.region_meas.compl, he, integral_finsetSum _ (fun i _ =>
    hi.indicator (P.piece_meas i))]

end Box


namespace Box
variable (P : Box (n+1))

def before (i : Fin (n+1)) (t : ℝ) : Set (V n) := {y | i.insertNth t y ∈ P.prior i}

def transverse (f : Density (n+1)) (i : Fin (n+1)) (t : ℝ) : Density n :=
  (P.before i t).indicator (sectionAt f i t)

theorem before_closed (i : Fin (n+1)) (t : ℝ) : IsClosed (P.before i t) := by
  have h : Continuous (fun y : V n => (i.insertNth t y : V (n+1))) := by
    apply continuous_pi
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨continuous_const, fun j => continuous_apply j⟩
  exact (P.prior_closed i).preimage h

theorem before_convex (i : Fin (n+1)) (t : ℝ) : Convex ℝ (P.before i t) := by
  intro x hx y hy a b ha hb h j hj
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj.ne
  have h1 := hx _ hj
  have h2 := hy _ hj
  simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
  exact convex_Icc _ _ h1 h2 ha hb h

theorem removed_le {f W : Density (n+1)} {K : ℝ} (ho : OnCube f)
    (hi : Integrable (fun x => W x * f x))
    (h : ∀ i, ∀ᵐ t, t ∈ P.band i →
      (∫ y, W (i.insertNth t y) * P.transverse f i t y) ≤ K/2) :
    (∫ x in P.regionᶜ, W x * f x) ≤ K * P.loss := by
  let F := fun x => W x * f x
  have hc : OnCube F := fun x hx => by simp [F, ho _ hx]
  rw [P.pieces_sum hi hc, loss, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let G := (P.piece i).indicator F
  have hg : Integrable G := hi.indicator (P.piece_meas i)
  have hb : MeasurableSet (P.band i) := measurableSet_Icc.diff measurableSet_Icc
  have hb' : volume (P.band i) < ⊤ :=
    lt_of_le_of_lt (measure_mono (show P.band i ⊆ Icc (-1:ℝ) 1 from sdiff_subset))
      measure_Icc_lt_top
  have hb'' : Integrable ((P.band i).indicator (fun _ => K/2)) :=
    (integrableOn_const hb'.ne).integrable_indicator hb
  rw [integrate_split hg i]
  refine le_trans (integral_mono_ae ((split_integrable_iff G i).mpr hg).integral_prod_left
    hb'' ?_) ?_
  · filter_upwards [h i] with t ht
    by_cases ht' : t ∈ P.band i
    · rw [indicator_of_mem ht']
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))) (ht ht')
      by_cases hy : i.insertNth t y ∈ P.prior i <;>
        simp [sectionAt, G, piece, indicator, ht', hy, F, transverse, before]
    · rw [indicator_of_notMem ht']
      simp [sectionAt, G, piece, ht']
  rw [integral_indicator hb, setIntegral_const, smul_eq_mul, P.band_vol]
  exact le_of_eq (by ring)

def Clipped (f : Density (n+1)) (σ : ℝ) : Prop :=
  ∀ i, ∀ᵐ t, t ∈ P.band i → 2 * marginal f i t ≤ 1 - σ

theorem transverse_le {f : Density (n+1)} (hf : IsLaw f)
    (i : Fin (n+1)) (t : ℝ) (y : V n) :
    P.transverse f i t y ≤ sectionAt f i t y :=
  by
    by_cases hy : y ∈ P.before i t
    · simp [transverse, hy]
    simpa [transverse, hy, sectionAt] using hf.nonneg (i.insertNth t y)

theorem transverse_nonneg {f : Density (n+1)} (hf : IsLaw f)
    (i : Fin (n+1)) (t : ℝ) (y : V n) : 0 ≤ P.transverse f i t y := by
  unfold transverse
  exact indicator_nonneg (fun _ _ => hf.nonneg _) _

theorem mass_lower {f : Density (n+1)} {σ : ℝ} (hf : IsLaw f) (ho : OnCube f)
    (hs : 0 < σ) (h : P.Clipped f σ) : 1-P.loss ≤ P.mass f := by
  have hb : (∫ x in P.regionᶜ, (1:ℝ)*f x) ≤ 1*P.loss := by
    refine P.removed_le (W := fun _ => 1) ho (hf.integrable.const_mul 1) ?_
    intro i
    filter_upwards [h i, ((split_integrable_iff f i).mpr hf.integrable).prod_right_ae] with t ht ht'
    intro hb
    simp only [one_mul]
    have h1 : (∫ y, P.transverse f i t y) ≤ marginal f i t :=
      integral_mono (ht'.indicator (P.before_closed _ _).measurableSet) ht'
        (P.transverse_le hf i t)
    linarith [ht hb]
  simp only [one_mul] at hb
  have h1 := integral_add_compl P.region_meas hf.integrable
  rw [hf.mass] at h1
  unfold mass
  linarith


/-- Normalized transverse law on the first removed face. -/
theorem transverse_law {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (i : Fin (n+1)) (t : ℝ) (ht : Integrable (sectionAt f i t)) :
    P.transverse f i t =ᵐ[volume] 0 ∨
      ∃ (p : ℝ) (g : Density n), 0 < p ∧ p ≤ marginal f i t ∧ IsLaw g ∧ OnCube g ∧
        (∀ y, P.transverse f i t y = p * g y) := by
  let F := P.transverse f i t
  let p := ∫ y, F y
  have hi : Integrable F := ht.indicator (P.before_closed _ _).measurableSet
  have hp : 0 ≤ p := integral_nonneg (P.transverse_nonneg hf i t)
  rcases hp.eq_or_lt with h | h
  · exact Or.inl ((integral_eq_zero_iff_of_nonneg (P.transverse_nonneg hf i t) hi).mp h.symm)
  have hp' : p ≤ marginal f i t := integral_mono hi ht (P.transverse_le hf i t)
  have hq := h.trans_le hp'
  obtain ⟨hg,ho⟩ := cond_law hf hc i t hq
  let g := fun y => F y / p
  have hs : ∀ y ∈ P.before i t, g y = marginal f i t / p * cond f i t y := by
    intro y hy
    simp only [g, F, transverse, indicator_of_mem hy, cond, ite_eq_right hq.ne']
    field_simp
  have hn : ∀ y ∉ P.before i t, g y = 0 := by
    intro y hy
    simp [g, F, transverse, hy]
  refine Or.inr ⟨p,g,h,hp',restrict_law hg (P.before_closed i t) (P.before_convex i t)
    (div_pos hq h) hs hn ?_, ?_, fun y => (mul_div_cancel₀ _ h.ne').symm⟩
  · unfold g
    rw [integral_div]
    exact div_self h.ne'
  intro y hy
  by_cases ha : y ∈ P.before i t
  · rw [hs _ ha, ho _ hy, mul_zero]
  exact hn y ha

theorem cut_estimate {f : Density (n+1)} {κ σ : ℝ} (hf : IsLaw f) (hc : OnCube f)
    (h : Scalar κ) (hk : 0 < κ) (hk1 : κ ≤ 1) (hs : 0 < σ) (hs1 : σ ≤ 1)
    (hcut : P.Clipped f σ) (i : Fin (n+1))
    (hb : ∀ᵐ t, MomentBound (sectionAt f i t) (κ*σ/6)) :
    ∀ᵐ t, t ∈ P.band i →
      (∫ y, score (i.insertNth t y : V (n+1)) * P.transverse f i t y) ≤ (2-κ*σ/3)/2 ∧
      ∀ u : V (n+1), N u ≤ 1 →
        (∫ y, L u (i.insertNth t y) * P.transverse f i t y) ≤ 3/2 := by
  filter_upwards [((split_integrable_iff f i).mpr hf.integrable).prod_right_ae, hcut i, hb]
    with t ht hσ hb'
  intro ht'
  have hkσ : κ*σ ≤ 1 := (mul_le_of_le_one_left hs.le hk1).trans hs1
  have ht1 : |t| ≤ 1 := abs_le.mpr ht'.1
  rcases P.transverse_law hf hc i t ht with h0 | ⟨p,g,hp,hpm,hg,ho,he⟩
  · have hz (W : Density n) : (∫ y, W y * P.transverse f i t y) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with y hy
      simp [hy]
    constructor
    · rw [hz]; linarith
    intro u _
    rw [hz]
    norm_num
  have hp1 : 2*p ≤ 1-σ := by linarith [hσ ht']
  have hh := jensen_restricted hb' hg ho hp
    (fun y => by rw [← he]; exact P.transverse_le hf i t y)
  constructor
  · have hh' := section_gap hk hk1 hs.le hp1 hh
    have he' : ∀ y, score (i.insertNth t y : V (n+1)) * P.transverse f i t y =
        p * ((3*t^2-1)*g y + score y * g y) := by
      intro y
      rw [score_split_coord, he]
      ring
    simp only [he', integral_const_mul, integral_add (hg.integrable.const_mul _)
      (score_int hg ho), hg.mass, mul_one]
    have hs' : (∫ y, score y * g y) ≤ (3-κ) * meanNorm g ^ 2 := by
      have hz := score_z hg ho 3
      rw [z_mean] at hz
      linarith only [hz, scalar_sum h hg ho]
    have ht2 : t^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht1
    linarith only [hh', mul_le_mul_of_nonneg_left hs' hp.le, mul_le_mul_of_nonneg_left ht2 hp.le]
  intro u hu
  have he' : ∀ y, L u (i.insertNth t y) * P.transverse f i t y =
      p * ((u i*t)*g y + L (i.removeNth u) y * g y) := by
    intro y
    rw [L_split, he]
    ring
  have h1 := L_int hg ho (i.removeNth u)
  simp only [he', integral_const_mul, integral_add (hg.integrable.const_mul _) h1.1,
    hg.mass, mul_one, h1.2]
  have h2 : L (i.removeNth u) (mean g) ≤ meanNorm g := L_le (N_remove hu i) _
  have h3 : u i*t ≤ 1 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le hu i)).trans ht1
  linarith only [hh, hkσ, mul_le_mul_of_nonneg_left h2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le,
    mul_nonneg hp.le (sq_nonneg (meanNorm g - 1)), hp1, hs]


theorem centroid {f : Density (n+1)} (hf : IsLaw f) (hc : OnCube f)
    (hm : meanNorm f ≤ 1) (hl : P.loss ≤ 1/2) (hq : 1-P.loss ≤ P.mass f)
    (hr : ∀ u : V (n+1), N u ≤ 1 → (∫ x in P.regionᶜ, L u x * f x) ≤ 3 * P.loss) :
    meanNorm (P.inner f) ≤ meanNorm f + 16 * P.loss := by
  have hp : 0 < P.mass f := by linarith
  let g := P.inner f
  have hg : IsLaw g := P.inner_law hf hp
  have ho : OnCube g := P.inner_onCube f
  obtain ⟨u,hu,he⟩ := direction (mean g)
  change L u (mean g) = meanNorm g at he
  let v := fun i => u i * (1-P.l i)
  have he' : ∀ y, L u (P.T y) * g y = L u P.center * g y + L v y * g y := by
    intro y
    rw [← add_mul]
    congr 1
    unfold L
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold T v
    ring
  have hi : (∫ y, L u (P.T y) * g y) = L u P.center + L v (mean g) := by
    simp only [he', integral_add (hg.integrable.const_mul _) (L_int hg ho v).1,
      integral_const_mul, hg.mass, mul_one, (L_int hg ho v).2]
  have hdiff : meanNorm g - (L u P.center + L v (mean g)) ≤ 2 * P.loss := by
    rw [← he]
    unfold L loss
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : |u i * P.center i| ≤ P.l i := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le hu i)).trans (P.le i)
    have h2 : u i * mean g i ≤ 1 := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le hu i)).trans (mean_abs hg ho i)
    unfold v
    linarith only [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left h2 (P.l_nonneg i)]
  have h3 := hr (-u) (by simpa [N] using hu)
  have hneg : ∀ x, L (-u) x * f x = -(L u x * f x) := by
    intro x
    simp [L, Finset.sum_neg_distrib]
  simp only [hneg, integral_neg] at h3
  have h4 := integral_add_compl P.region_meas (L_int hf hc u).1
  rw [P.integral_inner f (L u) hp, (L_int hf hc u).2, hi] at h4
  have h5 : L u (mean f) ≤ meanNorm f := L_le hu _
  have h6 := mul_le_mul_of_nonneg_left hdiff hp.le
  have h7 := mul_le_mul_of_nonneg_right (P.mass_le hf) P.loss_nonneg
  have h8 := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (P.mass_le hf))
  have h9 := mul_le_mul_of_nonneg_right hq P.loss_nonneg
  have h10 := mul_le_mul_of_nonneg_right hl P.loss_nonneg
  change meanNorm g ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith only [h3,h4,h5,h6,h7,h8,h9,h10,hq,P.loss_nonneg]

end Box


/-- Geometric part of trimming, independent of both deficit and affinity comparisons. -/
def BoxPrep (B ρ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      ∃ P : Box (m+1), P.loss ≤ t ∧ P.Clipped f (s/2) ∧ Off (P.inner f) s ∧ Flat (P.inner f) s

theorem box_estimates {B κ ρ : ℝ} (hs : Scalar κ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hb : 4 ≤ B) (hmgf : SectionMGF B ρ) (hprep : BoxPrep B ρ) : BoxEstimates B ρ := by
  intro s hs0 hs1
  let σ := s/2
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ1 : σ ≤ 1 := by unfold σ; linarith
  refine ⟨κ*σ/3, by positivity, ?_⟩
  intro t ht
  obtain ⟨d₁,hd₁,h1⟩ := hprep s hs0 hs1 (min t (1/2)) (by positivity)
  obtain ⟨d₂,hd₂,h2⟩ := hmgf (κ*σ/6) (by positivity)
  refine ⟨min 1 (min d₁ d₂),by positivity,?_⟩
  intro m f hf ho hp hz
  obtain ⟨P,hl,hclip,hoff,hflat⟩ := h1 f hf ho hp
    (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd := h2 f hf ho hp (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hq := P.mass_lower hf ho hσ hclip
  have hc := fun i => P.cut_estimate hf ho hs hk hk1 hσ hσ1 hclip i (hd i)
  refine ⟨P, hl.trans (min_le_left _ _), hq, hoff, hflat, ?_, ?_⟩
  · have hm : meanNorm f ≤ 1 := by
      have hx : z B f ≤ 1 := hz.trans (min_le_left _ _)
      nlinarith [mean_sq_le_z hs hk hb hf ho]
    apply P.centroid hf ho hm (hl.trans (min_le_right _ _)) hq
    intro u hu
    apply P.removed_le ho (L_int hf ho u).1
    intro i
    filter_upwards [hc i] with x hx
    exact fun h => (hx h).2 u hu
  apply P.removed_le ho (score_int hf ho)
  intro i
  filter_upwards [hc i] with x hx
  exact fun h => (hx h).1

end Affinity
end Diagonal

