-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Paths.Transport

/-!
## Conditional transport on a chord

The inputs from the uniform-section transport theorem are separated in
`UniformChord`. The approximation inputs are weak convergence of the
horizontal sections, convergence of the potentials and covariance bounds,
weak convergence of curvature measures, and differentiation of their
limiting measure along closed partitions.

The coupling, its projection, the centering identity, the curvature upper
bound and passage to the limit are treated below. Coordinates in the
horizontal cube are indexed by `Fin n` and the extra lift coordinates by
`Fin (k + 1)`. All squared distances are Euclidean sums.

-/

section Tests

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]


def push (P : ProbabilityMeasure X) (f : X → Y) (hf : Measurable f) :
    ProbabilityMeasure Y :=
  ⟨(P : Measure X).map f,
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩

theorem expect_push (P : ProbabilityMeasure X) (f : X → Y)
    (hf : Measurable f) (g : Y → ℝ) (hg : Measurable g) :
    expect (push P f hf) g = expect P (fun x => g (f x)) :=
  integral_map hf.aemeasurable hg.aestronglyMeasurable

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

theorem test_integrable (P : ProbabilityMeasure X) {f : X → ℝ}
    (hf : Continuous f) : Integrable f (P : Measure X) := by
  let g : C(X, ℝ) := ⟨f, hf⟩
  exact Integrable.of_bound hf.aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x => g.norm_coe_le_norm x)

def TestLimit (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) : Prop :=
  ∀ f : X → ℝ, Continuous f →
    Tendsto (fun k => expect (P k) f) atTop (𝓝 (expect Q f))

theorem TestLimit.subseq {P : ℕ → ProbabilityMeasure X}
    {Q : ProbabilityMeasure X} (h : TestLimit P Q)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TestLimit (fun k => P (σ k)) Q :=
  fun f hf => (h f hf).comp hσ

theorem test_limit_of_tendsto {P : ℕ → ProbabilityMeasure X}
    {Q : ProbabilityMeasure X} (h : Tendsto P atTop (𝓝 Q)) :
    TestLimit P Q := by
  intro f hf
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

theorem expect_center_sq (P : ProbabilityMeasure X)
    {f : X → ℝ} (hf : Continuous f) :
    expect P (fun x => (f x - expect P f) ^ 2) =
      expect P (fun x => f x ^ 2) - expect P f ^ 2 := by
  let m := expect P f
  have hi := test_integrable P hf
  have hi₂ : Integrable (fun x => f x ^ 2) (P : Measure X) :=
    test_integrable P (hf.pow 2)
  have he : (fun x => (f x - m) ^ 2) =
      (fun x => f x ^ 2 - 2 * m * f x + m ^ 2) := by
    funext x
    ring
  change expect P (fun x => (f x - m) ^ 2) =
    expect P (fun x => f x ^ 2) - m ^ 2
  rw [he]
  unfold expect
  erw [integral_add (hi₂.sub (hi.const_mul (2 * m))) (integrable_const _),
    integral_sub hi₂ (hi.const_mul (2 * m)), integral_const_mul,
    integral_const, smul_eq_mul]
  rw [show (∫ x, f x ∂(P : Measure X)) = m from rfl]
  simp [Measure.real_def] <;> ring

end Tests

section Cutoffs

variable {X : Type} [MetricSpace X]

/-- Continuous majorants of the indicator of a closed set. -/
theorem closed_cutoffs {s : Set X} (hs : IsClosed s) :
    ∃ u : ℕ → X → ℝ,
      (∀ k, Continuous (u k)) ∧
      (∀ k x, 0 ≤ u k x ∧ u k x ≤ 1) ∧
      (∀ k x, x ∈ s → u k x = 1) ∧
      (∀ x, Tendsto (fun k => u k x) atTop
        (𝓝 (s.indicator (fun _ => (1 : ℝ)) x))) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ _ => 0, fun _ => continuous_const,
      fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp
    · intro x
      simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  let u (k : ℕ) (x : X) := max 0 (1 - (k : ℝ) * Metric.infDist x s)
  have hu (k : ℕ) : Continuous (u k) :=
    continuous_const.max
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt s)))
  have hub (k : ℕ) (x : X) : 0 ≤ u k x ∧ u k x ≤ 1 := by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
  have hue (k : ℕ) (x : X) (hx : x ∈ s) : u k x = 1 := by
    simp [u, Metric.infDist_zero_of_mem hx]
  refine ⟨u, hu, hub, hue, ?_⟩
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    simp_rw [hue _ x hx]
    exact tendsto_const_nhds
  rw [indicator_of_notMem hx]
  have hd : 0 < Metric.infDist x s :=
    lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm (mt (hs.mem_iff_infDist_zero hne).mpr hx))
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist x s)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  have hkm : (m : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := (div_lt_iff₀ hd).mp (hm.trans_le hkm)
  exact (max_eq_left (sub_nonpos.mpr h1.le)).symm

variable [MeasurableSpace X] [BorelSpace X]

theorem indicator_test_limit (μ : Measure X) [IsFiniteMeasure μ]
    {s : Set X} (hs : MeasurableSet s) {u : ℕ → X → ℝ}
    (hu : ∀ k, Continuous (u k))
    (hb : ∀ k x, 0 ≤ u k x ∧ u k x ≤ 1)
    (hl : ∀ x, Tendsto (fun k => u k x) atTop
      (𝓝 (s.indicator (fun _ => (1 : ℝ)) x))) :
    Tendsto (fun k => ∫ x, u k x ∂μ) atTop (𝓝 (μ.real s)) := by
  have h : Tendsto (fun k => ∫ x, u k x ∂μ) atTop
      (𝓝 (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hu k).aestronglyMeasurable) (integrable_const _) ?_
      (Eventually.of_forall hl)
    intro k
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hb k x).1]
    exact (hb k x).2
  simpa only [integral_indicator_const _ hs, smul_eq_mul, mul_one] using h

/-- Closed-set upper semicontinuity derived from bounded continuous tests. -/
theorem closed_mass_limit {μ : ℕ → Measure X} {ν : Measure X}
    [IsFiniteMeasure ν] (hfin : ∀ k, IsFiniteMeasure (μ k))
    (hw : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν)))
    {s : Set X} (hs : IsClosed s) :
    Tendsto (fun k => max ((μ k).real s) (ν.real s)) atTop (𝓝 (ν.real s)) := by
  obtain ⟨u, hu, hb, he, hl⟩ := closed_cutoffs hs
  have ht := indicator_test_limit ν hs.measurableSet hu hb hl
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    exact Eventually.of_forall fun k => hr.trans_le (le_max_right _ _)
  intro r hr
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  filter_upwards [(hw (u j) (hu j) (hb j)).eventually (gt_mem_nhds hj)] with k hk
  letI : IsFiniteMeasure (μ k) := hfin k
  have hi : Integrable (u j) (μ k) := by
    refine Integrable.of_bound (hu j).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb j x).1]
    exact (hb j x).2
  have hle : (μ k).real s ≤ ∫ x, u j x ∂μ k := by
    have h := integral_mono
      ((integrable_const (μ := μ k) (1 : ℝ)).indicator hs.measurableSet) hi
      (show s.indicator (fun _ => (1 : ℝ)) ≤ u j from by
        intro x
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, he j x hx]
        · rw [indicator_of_notMem hx]
          exact (hb j x).1)
    simpa only [integral_indicator_const _ hs.measurableSet,
      smul_eq_mul, mul_one] using h
  exact max_lt (hle.trans_lt hk) hr

/-- Domination against nonnegative continuous scalar functions implies
domination of the actual measures. -/
theorem measure_le_of_tests [SecondCountableTopology X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ c * ∫ x, f x ∂ν) :
    μ ≤ ENNReal.ofReal c • ν := by
  have hopen (s : Set X) (hs : IsOpen s) : μ.real s ≤ c * ν.real s := by
    obtain ⟨u, hu, hb, _, hl⟩ := closed_cutoffs hs.isClosed_compl
    let v (k : ℕ) (x : X) := 1 - u k x
    have hv (k : ℕ) : Continuous (v k) := continuous_const.sub (hu k)
    have hvb (k : ℕ) (x : X) : 0 ≤ v k x ∧ v k x ≤ 1 := by
      unfold v
      exact ⟨sub_nonneg.mpr (hb k x).2, sub_le_self _ (hb k x).1⟩
    have hvl (x : X) : Tendsto (fun k => v k x) atTop
        (𝓝 (s.indicator (fun _ => (1 : ℝ)) x)) := by
      have hx := (tendsto_const_nhds (x := (1 : ℝ))).sub (hl x)
      by_cases hxs : x ∈ s <;> simpa [v, hxs] using hx
    exact le_of_tendsto_of_tendsto
      (indicator_test_limit μ hs.measurableSet hv hvb hvl)
      ((indicator_test_limit ν hs.measurableSet hv hvb hvl).const_mul c)
      (Eventually.of_forall fun k => h (v k) (hv k) (fun x => (hvb k x).1))
  letI : IsFiniteMeasure (ENNReal.ofReal c • ν) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine Measure.le_iff'.mpr fun s => ?_
  rw [s.measure_eq_iInf_isOpen (ENNReal.ofReal c • ν)]
  refine le_iInf fun t => le_iInf fun hst => le_iInf fun ht => ?_
  refine (measure_mono hst).trans ?_
  rw [smul_apply, smul_eq_mul]
  have hreal := ENNReal.ofReal_le_ofReal (hopen t ht)
  simpa only [Measure.real_def, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_toReal (measure_ne_top μ t),
    ENNReal.ofReal_toReal (measure_ne_top ν t)] using hreal

end Cutoffs

section Couplings


variable {ι κ : Type} [Fintype ι] [Fintype κ]


theorem continuous_coordinate (i : ι) : Continuous (coordinate i) :=
  continuous_subtypeVal.comp (continuous_apply i)


theorem continuous_mid : Continuous (mid (ι := ι)) := by
  apply continuous_pi
  intro i
  exact Continuous.subtype_mk
    ((((continuous_coordinate i).comp continuous_fst).add
      ((continuous_coordinate i).comp continuous_snd)).div_const 2) _

theorem mid_self (x : Box ι) : mid (x, x) = x := by
  funext i
  apply Subtype.ext
  change ((x i).val + (x i).val) / 2 = (x i).val
  ring


theorem continuous_displacement (i : ι) : Continuous (displacement i) :=
  ((continuous_coordinate i).comp continuous_fst).sub
    ((continuous_coordinate i).comp continuous_snd)


def meanGapSq (A B : Law ι) : ℝ :=
  ∑ i, (bary A i - bary B i) ^ 2


variable {P : Joint ι} {A B O : Law ι} {γ : ℝ}

theorem Couples.marginals (h : Couples P A B) :
    (P : Measure (Box ι × Box ι)).map Prod.fst = (A : Measure (Box ι)) ∧
    (P : Measure (Box ι × Box ι)).map Prod.snd = (B : Measure (Box ι)) := by
  constructor
  · refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    erw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    exact (h f f.continuous).1
  · refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    erw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    exact (h f f.continuous).2

theorem MidTests.measure (h : MidTests P O γ) :
    (P : Measure (Box ι × Box ι)).map mid ≤
      ENNReal.ofReal (Real.exp γ) • (O : Measure (Box ι)) := by
  apply measure_le_of_tests (Real.exp_pos γ).le
  intro f hf hf₀
  rw [integral_map continuous_mid.measurable.aemeasurable hf.aestronglyMeasurable]
  exact h f hf hf₀

theorem coordinateCost_nonneg (P : Joint ι) (i : ι) : 0 ≤ coordinateCost P i :=
  integral_nonneg fun _ => sq_nonneg _

theorem centeredCost_nonneg (P : Joint ι) : 0 ≤ centeredCost P :=
  Finset.sum_nonneg fun i _ => coordinateCost_nonneg P i

theorem Couples.displacement_mean (h : Couples P A B) (i : ι) :
    expect P (displacement i) = bary A i - bary B i := by
  have hi := continuous_coordinate i
  have hp := h (coordinate i) hi
  change (∫ z, coordinate i z.1 - coordinate i z.2 ∂(P : Measure (Box ι × Box ι))) = _
  erw [integral_sub (test_integrable P (hi.comp continuous_fst))
    (test_integrable P (hi.comp continuous_snd))]
  exact congrArg₂ (fun x y : ℝ => x - y) hp.1 hp.2

theorem centeredCost_identity (P : Joint ι) :
    centeredCost P =
      rawCost P - ∑ i, expect P (displacement i) ^ 2 := by
  have hsum : rawCost P =
      ∑ i, expect P (fun z => displacement i z ^ 2) :=
    integral_finsetSum _ fun i _ =>
      test_integrable P ((continuous_displacement i).pow 2)
  rw [hsum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    expect_center_sq P (continuous_displacement i)

/-- Centering removes the same squared displacement of the means from
every coupling, including a nonoptimal one. -/
theorem Couples.centering (h : Couples P A B) :
    centeredCost P = rawCost P - meanGapSq A B := by
  rw [centeredCost_identity]
  simp_rw [h.displacement_mean]
  rfl


theorem Couples.wasserstein_le (h : Couples P A B) :
    centeredW2Sq A B ≤ rawCost P - meanGapSq A B := by
  rw [← h.centering]
  unfold centeredW2Sq
  refine ciInf_le ?_ (⟨P, h⟩ : {p : Joint ι // Couples p A B})
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact centeredCost_nonneg p.val

theorem Couples.optimal_centered (h : Couples P A B)
    (hopt : ∀ Q : Joint ι, Couples Q A B → rawCost P ≤ rawCost Q) :
    centeredCost P ≤ centeredW2Sq A B := by
  letI : Nonempty {p : Joint ι // Couples p A B} := ⟨⟨P, h⟩⟩
  unfold centeredW2Sq
  refine le_ciInf fun q => ?_
  rw [h.centering, q.property.centering]
  exact sub_le_sub_left_or_right (hopt q.val q.property) _
where
  sub_le_sub_left_or_right {x y : ℝ} (hxy : x ≤ y) (z : ℝ) :
      x - z ≤ y - z := sub_le_sub hxy le_rfl

theorem centeredCost_limit {p : ℕ → Joint ι} {q : Joint ι}
    (h : TestLimit p q) :
    Tendsto (fun k => centeredCost (p k)) atTop (𝓝 (centeredCost q)) := by
  have hr : Tendsto (fun k => rawCost (p k)) atTop (𝓝 (rawCost q)) := by
    apply h
    exact continuous_finsetSum _ fun i _ => (continuous_displacement i).pow 2
  have hm : Tendsto (fun k => ∑ i, expect (p k) (displacement i) ^ 2)
      atTop (𝓝 (∑ i, expect q (displacement i) ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (h _ (continuous_displacement i)).pow 2
  simp_rw [centeredCost_identity]
  exact hr.sub hm

theorem compact_joint {ι : Type} [Fintype ι] (p : ℕ → Joint ι) :
    ∃ q : Joint ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TestLimit (fun k => p (σ k)) q := by
  let _ : MetricSpace (Joint ι) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨q, σ, hσ, hq⟩ := CompactSpace.tendsto_subseq p
  exact ⟨q, σ, hσ, test_limit_of_tendsto hq⟩

theorem couples_limit {p : ℕ → Joint ι} {a b : ℕ → Law ι}
    (hp : TestLimit p P) (ha : TestLimit a A) (hb : TestLimit b B)
    (hc : ∀ k, Couples (p k) (a k) (b k)) :
    Couples P A B := by
  intro f hf
  constructor
  · exact tendsto_nhds_unique
      (hp _ (hf.comp continuous_fst))
      ((ha f hf).congr fun k => (hc k f hf).1.symm)
  · exact tendsto_nhds_unique
      (hp _ (hf.comp continuous_snd))
      ((hb f hf).congr fun k => (hc k f hf).2.symm)

theorem midpoint_limit {p : ℕ → Joint ι} {o : ℕ → Law ι} {γk : ℕ → ℝ}
    (hp : TestLimit p P) (ho : TestLimit o O)
    (hγ : Tendsto γk atTop (𝓝 γ))
    (hm : ∀ k, MidTests (p k) (o k) (γk k)) :
    MidTests P O γ := by
  intro f hf hf₀
  exact le_of_tendsto_of_tendsto
    (hp _ (hf.comp continuous_mid))
    (((Real.continuous_exp.tendsto γ).comp hγ).mul (ho f hf))
    (Eventually.of_forall fun k => hm k f hf hf₀)

end Couplings

section Projection

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def horizontal (x : Box (ι ⊕ κ)) : Box ι := fun i => x (.inl i)

def horizontalPair (z : Box (ι ⊕ κ) × Box (ι ⊕ κ)) : Box ι × Box ι :=
  (horizontal z.1, horizontal z.2)

theorem continuous_horizontal :
    Continuous (horizontal (ι := ι) (κ := κ)) :=
  continuous_pi fun i => continuous_apply (Sum.inl i : ι ⊕ κ)

theorem continuous_horizontalPair :
    Continuous (horizontalPair (ι := ι) (κ := κ)) :=
  (continuous_horizontal.comp continuous_fst).prodMk
    (continuous_horizontal.comp continuous_snd)

def horizontalLaw (A : Law (ι ⊕ κ)) : Law ι :=
  push A horizontal continuous_horizontal.measurable

def horizontalJoint (P : Joint (ι ⊕ κ)) : Joint ι :=
  push P horizontalPair continuous_horizontalPair.measurable

theorem horizontal_expect (A : Law (ι ⊕ κ))
    (f : Box ι → ℝ) (hf : Continuous f) :
    expect (horizontalLaw A) f = expect A (fun x => f (horizontal x)) :=
  expect_push A horizontal continuous_horizontal.measurable f hf.measurable

theorem horizontal_joint_expect (P : Joint (ι ⊕ κ))
    (f : Box ι × Box ι → ℝ) (hf : Continuous f) :
    expect (horizontalJoint P) f = expect P (fun z => f (horizontalPair z)) :=
  expect_push P horizontalPair continuous_horizontalPair.measurable f hf.measurable

theorem horizontal_mid (z : Box (ι ⊕ κ) × Box (ι ⊕ κ)) :
    mid (horizontalPair z) = horizontal (mid z) := rfl

variable {P : Joint (ι ⊕ κ)} {A B O : Law (ι ⊕ κ)} {γ : ℝ}

theorem Couples.horizontal (h : Couples P A B) :
    Couples (horizontalJoint P) (horizontalLaw A) (horizontalLaw B) := by
  intro f hf
  erw [horizontal_joint_expect _ _ (hf.comp continuous_fst),
    horizontal_joint_expect _ _ (hf.comp continuous_snd),
    horizontal_expect _ _ hf, horizontal_expect _ _ hf]
  exact h _ (hf.comp continuous_horizontal)

theorem MidTests.horizontal (h : MidTests P O γ) :
    MidTests (horizontalJoint P) (horizontalLaw O) γ := by
  intro f hf hf₀
  erw [horizontal_joint_expect _ _ (hf.comp continuous_mid),
    horizontal_expect _ _ hf]
  exact h _ (hf.comp continuous_horizontal) (fun x => hf₀ (Transport.horizontal x))

theorem horizontal_coordinateCost (P : Joint (ι ⊕ κ)) (i : ι) :
    coordinateCost (horizontalJoint P) i = coordinateCost P (.inl i) := by
  unfold coordinateCost
  rw [horizontal_joint_expect P _ (continuous_displacement i)]
  erw [horizontal_joint_expect P _
    (((continuous_displacement i).sub continuous_const).pow 2)]
  rfl

/-- The exact cost discarded by horizontal projection. -/
theorem horizontal_cost_decomposition (P : Joint (ι ⊕ κ)) :
    centeredCost P = centeredCost (horizontalJoint P) +
      ∑ j : κ, coordinateCost P (.inr j) := by
  unfold centeredCost
  rw [Fintype.sum_sum_type]
  simp_rw [horizontal_coordinateCost]

theorem horizontal_cost_le (P : Joint (ι ⊕ κ)) :
    centeredCost (horizontalJoint P) ≤ centeredCost P := by
  rw [horizontal_cost_decomposition]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => coordinateCost_nonneg P (.inr j))


theorem UniformChord.project {K : ℝ} (h : UniformChord A B O γ K) :
    ∃ p : Joint ι,
      Couples p (horizontalLaw A) (horizontalLaw B) ∧
      MidTests p (horizontalLaw O) γ ∧ centeredCost p ≤ K := by
  obtain ⟨p, hp, hopt, hm⟩ := h.midpoint
  exact ⟨horizontalJoint p, hp.horizontal, hm.horizontal,
    (horizontal_cost_le p).trans ((hp.optimal_centered hopt).trans h.path)⟩

end Projection

section Curvature


theorem speed_nonneg (g : ℝ → ℝ) (t : ℝ) : 0 ≤ speed g t :=
  Real.sqrt_nonneg _

/-- Scalar Cauchy inequality on one cell, with an upper bound on the
second moment that may include singular curvature mass. -/
theorem cell_cauchy {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hm : 0 < μ.real univ) {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    {u : ℝ} (hu : (∫ x, f x ^ 2 ∂μ) ≤ u) :
    (∫ x, f x ∂μ) ≤ Real.sqrt (μ.real univ * u) := by
  let m := μ.real univ
  let L := ∫ x, f x ∂μ
  let t := L / m
  have ht : m * t = L := mul_div_cancel₀ _ hm.ne'
  have h : 2 * t * L ≤ m * t ^ 2 + u := by
    have h₀ := integral_mono (hf.const_mul (2 * t))
      ((integrable_const (t ^ 2)).add hf₂)
      (show (fun x => 2 * t * f x) ≤ (fun x => t ^ 2 + f x ^ 2) from by
        intro x
        nlinarith [sq_nonneg (f x - t)])
    simp only [Pi.add_apply] at h₀
    rw [integral_const_mul, integral_add (integrable_const _) hf₂,
      integral_const, smul_eq_mul] at h₀
    exact h₀.trans (add_le_add le_rfl hu)
  have hsq : L ^ 2 ≤ m * u := by
    rw [← ht] at h ⊢
    nlinarith only [mul_le_mul_of_nonneg_left h hm.le]
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hs
  exact (le_abs_self L).trans hs

def stair {r : ℕ} (J : Fin r → Set ℝ) (w : Fin r → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (J i).indicator (fun _ => w i) x

theorem stair_at {r : ℕ} {J : Fin r → Set ℝ} {x : ℝ}
    {i : Fin r} (hi : x ∈ J i) (hu : ∀ j, x ∈ J j → j = i)
    (w : Fin r → ℝ) : stair J w x = w i := by
  unfold stair
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · exact fun j _ hji => indicator_of_notMem (fun hj => hji (hu j hj)) _
  · simp

theorem stair_nonneg {r : ℕ} (J : Fin r → Set ℝ) {w : Fin r → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : ℝ) : 0 ≤ stair J w x := by
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : x ∈ J i
  · rw [indicator_of_mem hi]
    exact hw i
  · rw [indicator_of_notMem hi]

theorem stair_integrable {r : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    {J : Fin r → Set ℝ} (hJ : ∀ i, IsClosed (J i)) (w : Fin r → ℝ) :
    Integrable (stair J w) μ :=
  integrable_finsetSum _ fun i _ =>
    (integrable_const (w i)).indicator (hJ i).measurableSet

theorem integral_stair {r : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    {J : Fin r → Set ℝ} (hJ : ∀ i, IsClosed (J i)) (w : Fin r → ℝ) :
    (∫ x, stair J w x ∂μ) = ∑ i, μ.real (J i) * w i := by
  unfold stair
  rw [integral_finsetSum _ fun i _ =>
    (integrable_const (w i)).indicator (hJ i).measurableSet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hJ i).measurableSet, smul_eq_mul]

theorem integral_partition {r : ℕ} {μ : Measure ℝ}
    {J : Fin r → Set ℝ} (hJ : ∀ i, IsClosed (J i))
    (hp : ∀ᵐ x ∂μ, ∃! i, x ∈ J i)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in J i, f x ∂μ := by
  symm
  simp_rw [← integral_indicator (hJ _).measurableSet]
  rw [← integral_finsetSum _ fun i _ => hf.indicator (hJ i).measurableSet]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  obtain ⟨i, hi, hu⟩ := hx
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · exact fun j _ hji => indicator_of_notMem (fun hj => hji (hu j hj)) _
  · simp

/-- Uniform square-integrability and almost everywhere convergence suffice
to pass an upper bound involving the square of an integral to the limit. -/
theorem pass_square_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M r x : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hF : ∀ k, Integrable (F k) μ)
    (hF₂ : ∀ k, Integrable (fun t => F k t ^ 2) μ)
    (hpos : ∀ k t, 0 ≤ F k t)
    (hbound : ∀ k, (∫ t, F k t ^ 2 ∂μ) ≤ M)
    (hf : Integrable f μ) (hf₀ : ∀ t, 0 ≤ f t)
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun k => F k t) atTop (𝓝 (f t)))
    (hx : ∀ k, x ≤ r * (∫ t, F k t ∂μ) ^ 2) :
    x ≤ r * (∫ t, f t ∂μ) ^ 2 := by
  have hcut (K : ℝ) (hK : 0 < K) :
      x ≤ r * ((∫ t, f t ∂μ) + M / K) ^ 2 := by
    let W (k : ℕ) (t : ℝ) := min (F k t) K
    let w (t : ℝ) := min (f t) K
    have hc : Continuous (fun y : ℝ => min y K) :=
      continuous_id.min continuous_const
    have hint (v : ℝ → ℝ) (hv : Integrable v μ) (hv₀ : ∀ t, 0 ≤ v t) :
        Integrable (fun t => min (v t) K) μ := by
      refine Integrable.of_bound
        (hc.measurable.comp_aemeasurable hv.aemeasurable).aestronglyMeasurable K
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hv₀ t) hK.le)]
      exact min_le_right _ _
    have hWi (k : ℕ) : Integrable (W k) μ := hint _ (hF k) (hpos k)
    have hwi : Integrable w μ := hint _ hf hf₀
    have hwlim : Tendsto (fun k => ∫ t, W k t ∂μ) atTop
        (𝓝 (∫ t, w t ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => K)
        (fun k => (hWi k).aestronglyMeasurable) (integrable_const K) ?_ ?_
      · intro k
        refine Eventually.of_forall fun t => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W k t from
          le_min (hpos k t) hK.le)]
        exact min_le_right _ _
      · filter_upwards [hlim] with t ht
        exact (hc.tendsto _).comp ht
    have hmaj (k : ℕ) :
        (∫ t, F k t ∂μ) ≤ (∫ t, W k t ∂μ) + M / K := by
      have hpt (t : ℝ) : F k t ≤ W k t + F k t ^ 2 / K := by
        unfold W
        rcases le_total (F k t) K with h | h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hK.le)
        · rw [min_eq_right h]
          have hh : F k t ≤ F k t ^ 2 / K := by
            apply (le_div_iff₀ hK).mpr
            nlinarith [mul_le_mul_of_nonneg_left h (hpos k t)]
          linarith
      have hi := integral_mono (hF k) ((hWi k).add ((hF₂ k).div_const K)) hpt
      simp only [Pi.add_apply] at hi
      rw [integral_add (hWi k) ((hF₂ k).div_const K), integral_div] at hi
      exact hi.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hbound k) hK.le))
    have hx' : x ≤ r * ((∫ t, w t ∂μ) + M / K) ^ 2 := by
      refine ge_of_tendsto (((hwlim.add_const (M / K)).pow 2).const_mul r)
        (Eventually.of_forall fun k => ?_)
      exact (hx k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (integral_nonneg (hpos k)) (hmaj k) 2) hr)
    have hwle : (∫ t, w t ∂μ) ≤ ∫ t, f t ∂μ :=
      integral_mono hwi hf fun t => min_le_left _ _
    have hw₀ : 0 ≤ ∫ t, w t ∂μ :=
      integral_nonneg fun t => le_min (hf₀ t) hK.le
    exact hx'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hw₀ (div_nonneg hM hK.le))
        (add_le_add hwle le_rfl) 2) hr)
  have ht : Tendsto (fun K : ℝ => M / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht' := ((ht.const_add (∫ t, f t ∂μ)).pow 2).const_mul r
  rw [add_zero] at ht'
  exact ge_of_tendsto ht' ((eventually_gt_atTop (0 : ℝ)).mono hcut)

/-- Measure and partition data for passing to the limit in a path estimate.
On each closed set, `ac` bounds the integral of the squared speed
against `ρ` by the mass of the approximating measure.
The closed cells cover uniquely almost everywhere for `ρ` and
have multiplicity at most two everywhere.

In `Lifting.data_of_potentials`, `ρ` is Lebesgue measure on the chord, the cells
are dyadic and the curvature measures are restricted to a larger half-open interval. -/
structure CurvatureData (ρ ν : Measure ℝ)
    (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ) where
  approx : ℕ → Measure ℝ
  finite : ∀ k, IsFiniteMeasure (approx k)
  weak : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    Tendsto (fun k => ∫ x, f x ∂approx k) atTop (𝓝 (∫ x, f x ∂ν))
  ac : ∀ k (J : Set ℝ), IsClosed J →
    (∫ t in J, speed (G k) t ^ 2 ∂ρ) ≤ (approx k).real J
  integrable : ∀ k, Integrable (speed (G k)) ρ
  square_integrable : ∀ k, Integrable (fun t => speed (G k) t ^ 2) ρ
  limit_integrable : Integrable (speed g) ρ
  cell : ∀ d : ℕ, Fin (2 ^ d) → Set ℝ
  closed : ∀ d i, IsClosed (cell d i)
  width : ∀ d i, 0 < ρ.real (cell d i)
  partition : ∀ d, ∀ᵐ t ∂ρ, ∃! i, t ∈ cell d i
  overlap : ∀ d t, stair (cell d) (fun _ => 1) t ≤ 2
  differentiation : ∀ᵐ t ∂ρ,
    Tendsto (fun d => stair (cell d)
      (fun i => ν.real (cell d i) / ρ.real (cell d i)) t)
      atTop (𝓝 (g t))

namespace CurvatureData

variable {ρ ν : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

def weight (D : CurvatureData ρ ν G g) (d : ℕ) (i : Fin (2 ^ d)) : ℝ :=
  Real.sqrt (ν.real (D.cell d i) / ρ.real (D.cell d i))

def rootStep (D : CurvatureData ρ ν G g) (d : ℕ) : ℝ → ℝ :=
  stair (D.cell d) (D.weight d)

theorem weight_sq (D : CurvatureData ρ ν G g) (d : ℕ) (i : Fin (2 ^ d)) :
    ρ.real (D.cell d i) * D.weight d i ^ 2 = ν.real (D.cell d i) := by
  have hn : 0 ≤ ν.real (D.cell d i) := ENNReal.toReal_nonneg
  unfold weight
  rw [Real.sq_sqrt (div_nonneg hn (D.width d i).le),
    mul_div_cancel₀ _ (D.width d i).ne']

theorem weight_integral (D : CurvatureData ρ ν G g)
    (d : ℕ) (i : Fin (2 ^ d)) :
    ρ.real (D.cell d i) * D.weight d i =
      Real.sqrt (ρ.real (D.cell d i) * ν.real (D.cell d i)) := by
  let m := ρ.real (D.cell d i)
  let v := ν.real (D.cell d i)
  have hm : 0 < m := D.width d i
  change m * Real.sqrt (v / m) = Real.sqrt (m * v)
  calc
    _ = Real.sqrt (m ^ 2 * (v / m)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
    _ = _ := by rw [sq, mul_assoc, mul_div_cancel₀ _ hm.ne']

theorem step_integrable (D : CurvatureData ρ ν G g) (d : ℕ) :
    Integrable (D.rootStep d) ρ :=
  stair_integrable ρ (D.closed d) _

theorem step_nonneg (D : CurvatureData ρ ν G g) (d : ℕ) (x : ℝ) :
    0 ≤ D.rootStep d x :=
  stair_nonneg _ (fun _ => Real.sqrt_nonneg _) x

theorem step_square_ae (D : CurvatureData ρ ν G g) (d : ℕ) :
    (fun t => D.rootStep d t ^ 2) =ᵐ[ρ]
      stair (D.cell d) (fun i => D.weight d i ^ 2) := by
  filter_upwards [D.partition d] with t ht
  obtain ⟨i, hi, hu⟩ := ht
  unfold rootStep
  rw [stair_at hi hu, stair_at hi hu]

theorem step_square_integrable (D : CurvatureData ρ ν G g) (d : ℕ) :
    Integrable (fun t => D.rootStep d t ^ 2) ρ :=
  (stair_integrable ρ (D.closed d) (fun i => D.weight d i ^ 2)).congr
    (D.step_square_ae d).symm

theorem step_square_bound (D : CurvatureData ρ ν G g) (d : ℕ) :
    (∫ t, D.rootStep d t ^ 2 ∂ρ) ≤ ν.real univ * 2 := by
  rw [integral_congr_ae (D.step_square_ae d),
    integral_stair ρ (D.closed d)]
  simp_rw [D.weight_sq d]
  have h := integral_mono (stair_integrable ν (D.closed d) (fun _ => 1))
    (integrable_const (2 : ℝ)) (D.overlap d)
  rw [integral_stair ν (D.closed d), integral_const, smul_eq_mul] at h
  simpa only [mul_one] using h

theorem step_limit (D : CurvatureData ρ ν G g) :
    ∀ᵐ t ∂ρ, Tendsto (fun d => D.rootStep d t) atTop (𝓝 (speed g t)) := by
  have hp : ∀ᵐ t ∂ρ, ∀ d, ∃! i, t ∈ D.cell d i :=
    ae_all_iff.mpr D.partition
  filter_upwards [D.differentiation, hp] with t ht hpt
  refine ((Real.continuous_sqrt.tendsto _).comp ht).congr' ?_
  refine Eventually.of_forall fun d => ?_
  obtain ⟨i, hi, hu⟩ := hpt d
  change Real.sqrt (stair (D.cell d)
    (fun j => ν.real (D.cell d j) / ρ.real (D.cell d j)) t) =
      stair (D.cell d) (D.weight d) t
  rw [stair_at hi hu, stair_at hi hu]
  rfl

/-- The finite partition estimate is proved before the mesh tends to zero.
The maximum in `mass` gives an upper majorant with a genuine scalar limit,
even when the limiting curvature has atoms at the cell endpoints. -/
theorem partition_bound (D : CurvatureData ρ ν G g) (d : ℕ) :
    ∃ S : ℕ → ℝ,
      Tendsto S atTop (𝓝 (∫ t, D.rootStep d t ∂ρ)) ∧
      ∀ k, (∫ t, speed (G k) t ∂ρ) ≤ S k := by
  let J := D.cell d
  let mass (k : ℕ) (i : Fin (2 ^ d)) :=
    max ((D.approx k).real (J i)) (ν.real (J i))
  let S (k : ℕ) := ∑ i, Real.sqrt (ρ.real (J i) * mass k i)
  have hm (i : Fin (2 ^ d)) :
      Tendsto (fun k => mass k i) atTop (𝓝 (ν.real (J i))) :=
    closed_mass_limit D.finite D.weak (D.closed d i)
  refine ⟨S, ?_, ?_⟩
  · unfold rootStep
    rw [integral_stair ρ (D.closed d)]
    simp_rw [D.weight_integral d]
    exact tendsto_finsetSum _ fun i _ =>
      (Real.continuous_sqrt.tendsto _).comp ((hm i).const_mul (ρ.real (J i)))
  intro k
  rw [integral_partition (D.closed d) (D.partition d) (D.integrable k)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hwidth : 0 < (ρ.restrict (J i)).real univ := by
    simpa only [Measure.real_def, Measure.restrict_apply_univ] using D.width d i
  have hu : (∫ t in J i, speed (G k) t ^ 2 ∂ρ) ≤ mass k i :=
    (D.ac k (J i) (D.closed d i)).trans (le_max_left _ _)
  have hcs := cell_cauchy hwidth
    ((D.integrable k).integrableOn (s := J i))
    ((D.square_integrable k).integrableOn (s := J i)) hu
  simpa only [Measure.real_def, Measure.restrict_apply_univ] using hcs

/-- Upper semicontinuity of the curvature contribution along any
subsequence on which the scalar costs converge. -/
theorem cost_limit (D : CurvatureData ρ ν G g)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {r : ℕ → ℝ} {R : ℝ} (hr : Tendsto r atTop (𝓝 R))
    (hr₀ : ∀ k, 0 ≤ r k)
    {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (hcost : ∀ k, u k ≤ r (σ k) * (∫ t, speed (G (σ k)) t ∂ρ) ^ 2) :
    L ≤ R * (∫ t, speed g t ∂ρ) ^ 2 := by
  have hR := ge_of_tendsto hr (Eventually.of_forall hr₀)
  refine pass_square_integral (F := D.rootStep) (f := speed g)
    (M := ν.real univ * 2) hR
    (mul_nonneg ENNReal.toReal_nonneg (by norm_num))
    D.step_integrable D.step_square_integrable D.step_nonneg
    D.step_square_bound D.limit_integrable (speed_nonneg g) D.step_limit ?_
  intro d
  obtain ⟨S, hS, hmaj⟩ := D.partition_bound d
  refine le_of_tendsto_of_tendsto hu
    ((hr.comp hσ).mul ((hS.comp hσ).pow 2)) (Eventually.of_forall fun k => ?_)
  exact (hcost k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg (speed_nonneg _)) (hmaj (σ k)) 2)
    (hr₀ (σ k)))

end CurvatureData

end Curvature

section Chord


theorem gap_limit {v : ℝ → ℝ} {V : ℕ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hv : ∀ t ∈ Icc a b, Tendsto (fun k => V k t) atTop (𝓝 (v t))) :
    Tendsto (fun k => gap (V k) a b) atTop (𝓝 (gap v a b)) := by
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  exact (((hv a ⟨le_rfl, hab⟩).add (hv b ⟨hab, le_rfl⟩)).div_const 2).sub
    (hv _ hm)

variable {ι : Type} [Fintype ι]

/-- Both inequalities of the conditional path estimate hold for one and
the same endpoint coupling. -/
structure PathEstimate (A B O : Law ι) (P : Joint ι) (γ K : ℝ) : Prop where
  endpoints : Couples P A B
  midpoint : MidTests P O γ
  lower : centeredW2Sq A B ≤ rawCost P - meanGapSq A B
  upper : rawCost P - meanGapSq A B ≤ K

theorem PathEstimate.midpoint_measure {A B O : Law ι} {P : Joint ι}
    {γ K : ℝ} (h : PathEstimate A B O P γ K) :
    (P : Measure (Box ι × Box ι)).map mid ≤
      ENNReal.ofReal (Real.exp γ) • (O : Measure (Box ι)) :=
  h.midpoint.measure

theorem PathEstimate.wasserstein {A B O : Law ι} {P : Joint ι}
    {γ K : ℝ} (h : PathEstimate A B O P γ K) :
    centeredW2Sq A B ≤ K :=
  h.lower.trans h.upper

/-- The point chord uses identical variables. -/
theorem point_chord (A : Law ι) (v g : ℝ → ℝ) (a C R : ℝ) :
    ∃ P : Joint ι, PathEstimate A A A P (gap v a a)
      (C * R * pathLength a a g ^ 2) := by
  let j : Box ι → Box ι × Box ι := fun x => (x, x)
  have hj : Continuous j := continuous_id.prodMk continuous_id
  let P := push A j hj.measurable
  have he (f : Box ι × Box ι → ℝ) (hf : Continuous f) :
      expect P f = expect A (fun x => f (x, x)) :=
    expect_push A j hj.measurable f hf.measurable
  have hp : Couples P A A := by
    intro f hf
    exact ⟨he _ (hf.comp continuous_fst), he _ (hf.comp continuous_snd)⟩
  have hgap : gap v a a = 0 := by
    unfold gap
    rw [show (a + a) / 2 = a by ring]
    ring
  have hm : MidTests P A (gap v a a) := by
    intro f hf _
    rw [he (fun z => f (mid z)) (hf.comp continuous_mid), hgap, Real.exp_zero, one_mul]
    simp only [mid_self, le_refl]
  have hc : rawCost P = 0 := by
    unfold rawCost
    rw [he (fun z => ∑ i, displacement i z ^ 2) (continuous_finsetSum _ fun i _ =>
      (continuous_displacement i).pow 2)]
    simp [expect, displacement]
  refine ⟨P, hp, hm, hp.wasserstein_le, ?_⟩
  simp [hc, meanGapSq, pathLength]

/-- Passing from estimates on lifted laws to an estimate on their limits.

`A`, `B` and `O` are limits of the three projected laws. On the chord,
the potentials converge pointwise to `v`. The speed data are related
to `g` by `CurvatureData`, and the nonnegative bounds converge to `R`.

In `section_path` the limits are the conditional laws at the endpoints
and midpoint, `v` is the negative log marginal, `g` its curvature density
for the absolutely continuous part, and `R` a covariance bound at least one. -/
theorem conditional_path
    {n : ℕ} {a b C R : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (A B O : Law (Fin n))
    (v g : ℝ → ℝ)
    (N : ℕ → ℕ) (A' B' O' : ∀ k : ℕ, Law (Fin n ⊕ Fin (N k + 1)))
    (v' g' : ℕ → ℝ → ℝ) (R' : ℕ → ℝ)
    (hA : TestLimit (fun k => horizontalLaw (A' k)) A)
    (hB : TestLimit (fun k => horizontalLaw (B' k)) B)
    (hO : TestLimit (fun k => horizontalLaw (O' k)) O)
    (hv : ∀ t ∈ Icc a b, Tendsto (fun k => v' k t) atTop (𝓝 (v t)))
    (hR : Tendsto R' atTop (𝓝 R)) (hR₀ : ∀ k, 0 ≤ R' k)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (D : CurvatureData (volume.restrict (Icc a b)) ν g' g)
    (hlift : ∀ k, UniformChord (A' k) (B' k) (O' k)
      (gap (v' k) a b) (C * R' k * pathLength a b (g' k) ^ 2)) :
    ∃ P : Joint (Fin n), PathEstimate A B O P (gap v a b)
      (C * R * pathLength a b g ^ 2) := by
  have hproject (k : ℕ) :
      ∃ p : Joint (Fin n),
        Couples p (horizontalLaw (A' k)) (horizontalLaw (B' k)) ∧
        MidTests p (horizontalLaw (O' k)) (gap (v' k) a b) ∧
        centeredCost p ≤ C * R' k * pathLength a b (g' k) ^ 2 :=
    (hlift k).project
  choose p hp hm hc using hproject
  obtain ⟨P, σ, hσ, hP⟩ := compact_joint p
  have ht := hσ.tendsto_atTop
  have hend : Couples P A B :=
    couples_limit hP (hA.subseq ht) (hB.subseq ht) (fun k => hp (σ k))
  have hmid : MidTests P O (gap v a b) :=
    midpoint_limit hP (hO.subseq ht) ((gap_limit hab hv).comp ht)
      (fun k => hm (σ k))
  have hcost : centeredCost P ≤ C * R * pathLength a b g ^ 2 := by
    exact D.cost_limit ht (hR.const_mul C) (fun k => mul_nonneg hC (hR₀ k))
      (centeredCost_limit hP) (fun k => hc (σ k))
  refine ⟨P, hend, hmid, hend.wasserstein_le, ?_⟩
  rwa [← hend.centering]

end Chord

end Diagonal.Paths.Transport
