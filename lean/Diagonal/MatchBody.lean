-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchLift
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

/-- Matrix integral with respect to the fixed measure 2⁻ⁿ dx. -/
def score (S : Set (V n)) : Mat n := Matrix.of fun i j =>
  ∫ x in S, (3 * (x i * x j) - (1 : Mat n) i j) * ((2 : ℝ)^n)⁻¹

def raw (f : Density n) : Mat n :=
  Matrix.of fun i j => ∫ x, x i * x j * f x

variable {K : Set (V n)}

open LogConcaveEntropy278.Affine in
theorem score_raw (hK : Body K) (hv : volume.real K = 2 ^ n) :
    score K = (3 : ℝ) • raw (uniform K) - 1 := by
  have hf := hK.isLaw
  ext i j
  let g := fun x : V n => (3 * (x i * x j) - (1 : Mat n) i j) * ((2 : ℝ)^n)⁻¹
  have he : K.indicator g = fun x => 3 * (x i * x j * uniform K x) -
      (1 : Mat n) i j * uniform K x := by
    funext x
    by_cases h : x ∈ K <;> simp [g, uniform, h, hv]
    ring
  change (∫ x in K, g x) = _
  rw [← integral_indicator hK.1.measurableSet, he,
    integral_sub ((integrable_coord_mul hf.asLogLaw.law hf.finiteMoments i j).const_mul _)
      (hf.integrable.const_mul _), integral_const_mul, integral_const_mul, hf.mass, mul_one]
  rfl

theorem score_diff (hK : Body K) :
    score K = score (K \ Q n) - score (Q n \ K) := by
  have hzero : score (Q n) = 0 := by
    have h : raw (cube n) = cov (cube n) := by
      ext i j
      simp [raw, cov, show mean (cube n) = 0 from cube_centered n]
    rw [score_raw (Q_body n) (volume_Q n)]
    change (3 : ℝ) • raw (cube n) - 1 = 0
    rw [h, cube_cov]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  ext i j
  let g := fun x : V n => (3 * (x i * x j) - (1 : Mat n) i j) * ((2 : ℝ)^n)⁻¹
  have hg : Continuous g := by unfold g; fun_prop
  have hq := Q_body n
  have hk := integral_inter_add_sdiff (μ := volume) hq.1.measurableSet (hg.continuousOn.integrableOn_compact hK.1)
  have hi := integral_inter_add_sdiff (μ := volume) hK.1.measurableSet (hg.continuousOn.integrableOn_compact hq.1)
  rw [inter_comm] at hi
  have hz : (∫ x in Q n, g x) = 0 := congrArg (fun A : Mat n => A i j) hzero
  change (∫ x in K, g x) = (∫ x in K \ Q n, g x) - (∫ x in Q n \ K, g x)
  linarith

open LogConcaveEntropy278.Affine in
theorem diag_cov_le {f : Density n} (hf : IsLaw f) (i : Fin n) :
    cov f i i ≤ raw f i i := by
  have h1 := integrable_coord hf.asLogLaw.law hf.finiteMoments i
  have h2 := integrable_coord_mul hf.asLogLaw.law hf.finiteMoments i i
  let m := mean f i
  have he : (fun x => (x - mean f) i * (x - mean f) i * f x) =
      fun x => x i * x i * f x - 2 * m * (x i * f x) + m ^ 2 * f x := by
    funext x
    simp only [Pi.sub_apply, m]
    ring
  unfold cov raw
  simp only [Matrix.of_apply, he]
  have hs : Integrable fun x => x i * x i * f x - 2 * m * (x i * f x) :=
    h2.sub (h1.const_mul _)
  rw [integral_add hs (hf.integrable.const_mul _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const_mul, hf.mass]
  change _ - 2 * m * m + m ^ 2 * 1 ≤ _
  nlinarith [sq_nonneg m]

theorem gap_uniform (hK : Body K) (hv : volume.real K = 2 ^ n) :
    G (uniform K) = -Real.log ((3 : ℝ) • cov (uniform K)).det := by
  have he : (fun x => uniform K x * Real.log (uniform K x)) =
      fun x => Real.log (((2 : ℝ)^n)⁻¹) * uniform K x := by
    funext x
    by_cases h : x ∈ K <;> simp [uniform, hv, h, mul_comm]
  unfold G
  rw [he, integral_const_mul, hK.isLaw.mass, Real.log_inv, Real.log_pow,
    Matrix.det_smul, Fintype.card_fin, Real.log_mul (by positivity) hK.isLaw.cov_posDef.det_pos.ne',
    Real.log_pow, show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem trace_gap (hK : Body K) (hv : volume.real K = 2 ^ n) :
    (score (Q n \ K)).trace ≤ G (uniform K) + (score (K \ Q n)).trace := by
  have hd := logdet_le (hK.isLaw.cov_posDef.smul (by norm_num : (0 : ℝ) < 3))
  rw [gap_uniform hK hv]
  have ht : ((3 : ℝ) • cov (uniform K)).trace - n ≤ (score K).trace := by
    rw [score_raw hK hv, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    gcongr
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (diag_cov_le hK.isLaw i) (by norm_num : (0 : ℝ) ≤ 3))
  rw [score_diff hK, Matrix.trace_sub] at ht
  linarith

/-- The shell widths are allowed to depend on the body. -/
def outerBox (α : V n) (j : ℕ) : Set (V n) :=
  {x | ∀ i, |x i| ≤ 1 + j * α i}

def shell (K : Set (V n)) (α : V n) (j : ℕ) :=
  (K \ outerBox α j) ∩ outerBox α (j+1)

/-- The two count estimates and the transverse slice estimates, before
absorption and summation. The volume and fraction can be upper envelopes
on the slices of the shell. The trace bound is one-sided. -/
def SliceInput (C c : ℝ) (K : Set (V n)) (x : ℝ) : Prop :=
  ∃ (α : V n) (l b : ℝ),
    (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = l + b ∧ 0 ≤ l ∧ 0 ≤ b ∧
    (l/4)^2 ≤ x * (l + l^2) ∧ b^2 ≤ C * x * (b + C * (l+b)^2) ∧
    (∃ j, K ⊆ outerBox α j) ∧
    ∀ j : ℕ, ∃ v q : ℝ, 0 ≤ v ∧ v ≤ C * Real.exp (c * j) ∧
      v * q ≤ C * Real.exp (-3 * c * j) ∧
      max (frob (score (shell K α j))) (score (shell K α j)).trace ≤
        (∑ i, α i) * C * ((1 + (j : ℝ))^2 * v * Real.sqrt q)

theorem shell_split (hK : Body K) {α : V n} (ha : ∀ i, 0 ≤ α i) (j : ℕ) :
    score (K \ outerBox α j) =
    score (shell K α j) + score (K \ outerBox α (j+1)) := by
  have hsub : outerBox α j ⊆ outerBox α (j+1) := by
    intro x hx i
    exact (hx i).trans (by push_cast; linarith [ha i])
  have hm : MeasurableSet (outerBox α (j+1)) := by
    unfold outerBox
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have he : (K \ outerBox α j) \ outerBox α (j+1) = K \ outerBox α (j+1) := by
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mt (@hsub x) h.2⟩, h.2⟩⟩
  ext i l
  let g := fun x : V n => (3 * (x i * x l) - (1 : Mat n) i l) * ((2 : ℝ)^n)⁻¹
  have hg : Continuous g := by unfold g; fun_prop
  have hs := integral_inter_add_sdiff (μ := volume) hm
    ((hg.continuousOn.integrableOn_compact hK.1).mono_set (sdiff_subset (t := outerBox α j)))
  rw [he] at hs
  exact hs.symm

def exteriorC (C c : ℝ) := (128 + 2*C) * C * (2*C) * ∑' j, shellWeight c j

theorem exteriorC_nonneg {C c : ℝ} (hC : 0 ≤ C) : 0 ≤ exteriorC C c :=
  mul_nonneg (by positivity) (shell_nonneg _)

theorem frob_add_le (A B : Mat n) : frob (A + B) ≤ frob A + frob B := by
  simpa [sub_neg_eq_add, show frob (-B) = frob B by simp [frob]] using frob_sub_le A (-B)

theorem exterior {C c x : ℝ} (hK : Body K) (hC : 0 < C) (hc : 0 < c) (hx : 0 ≤ x)
    (hs : x ≤ 1/32) (hs' : C^2 * x ≤ 1/2) (hin : SliceInput C c K x) :
    frob (score (K \ Q n)) ≤ exteriorC C c * x ∧
    (score (K \ Q n)).trace ≤ exteriorC C c * x := by
  obtain ⟨α, l, b, ha, hab, hl, hb, hr, he, ⟨J, hJ⟩, h⟩ := hin
  have hw := widths hl hb hC hx hs hs' hr he
  let D := (128 + 2*C) * x * C * (2*C)
  have hd : 0 ≤ D := by unfold D; positivity
  have hcost (j) : max (frob (score (shell K α j))) (score (shell K α j)).trace ≤
      D * shellWeight c j := by
    obtain ⟨v, q, hv, hv', hq, hbound⟩ := h j
    refine hbound.trans ?_
    rw [hab]
    have hfactor := slice_factor j hv hC.le hv' hq
    unfold D
    rw [mul_assoc _ (2*C)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hw hC.le) hfactor (by positivity)
      (by positivity)
  have hacc (j : ℕ) :
      frob (score (K \ Q n)) ≤ (∑ i ∈ Finset.range j, D * shellWeight c i) +
        frob (score (K \ outerBox α j)) ∧
      (score (K \ Q n)).trace ≤ (∑ i ∈ Finset.range j, D * shellWeight c i) +
        (score (K \ outerBox α j)).trace := by
    induction j with
    | zero =>
      have e : outerBox α 0 = Q n := by ext; simp [outerBox, Q]
      simp [e]
    | succ j ih =>
      rw [shell_split hK ha j] at ih
      rw [Finset.sum_range_succ, add_assoc, add_assoc]
      constructor
      · exact ih.1.trans (by
          gcongr
          exact (frob_add_le _ _).trans (add_le_add_left ((le_max_left _ _).trans (hcost j)) _))
      · rw [Matrix.trace_add] at ih
        exact ih.2.trans (by
          gcongr
          exact (le_max_right _ _).trans (hcost j))
  have hn : score (K \ outerBox α J) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hJ]
    ext
    simp [score]
  have hfinal := hacc J
  simp only [hn, Matrix.trace_zero, show frob (0 : Mat n) = 0 by simp [frob], add_zero] at hfinal
  have hsum : (∑ i ∈ Finset.range J, D * shellWeight c i) ≤ exteriorC C c * x := by
    rw [← Finset.mul_sum]
    have hh := (shell_summable hc).sum_le_tsum (Finset.range J)
      (fun j _ => by unfold shellWeight; positivity)
    refine (mul_le_mul_of_nonneg_left hh hd).trans_eq ?_
    unfold D exteriorC
    ring
  exact ⟨hfinal.1.trans hsum, hfinal.2.trans hsum⟩

/-- Two cube estimates, the bounded test and the Lˢ estimate after Hölder. -/
def OmittedInput (C : ℝ) (n k : ℕ) (K : Set (V (n+k))) (x : ℝ) : Prop :=
  let M := topBlock (n := n) (score (Q (n+k) \ K))
  frob M ≤ C * n * x ∧
    ∀ s : ℝ, 2 ≤ s → frob M ≤ C * s * x * Real.exp (-Real.log x / s)

theorem omitted {C x : ℝ} {k : ℕ} {L : Set (V (n+k))} (hC : 0 < C)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hin : OmittedInput C n k L x) :
    frob (topBlock (n := n) (score (Q (n+k) \ L))) ≤
      2 * C * Real.exp 1 * loss n x := by
  have hl := Real.log_nonpos hx hx'
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rw [loss_eq n hx]
  rcases le_total (n : ℝ) (1 - Real.log x) with h|h
  · rw [min_eq_left h]
    refine hin.1.trans ?_
    have hh : C ≤ 2 * C * Real.exp 1 := by nlinarith
    convert mul_le_mul_of_nonneg_right hh (show 0 ≤ x * (n : ℝ) by positivity) using 1
    ring
  rw [min_eq_right h]
  let s := 2 * (1 - Real.log x)
  have hs : 2 ≤ s := by unfold s; linarith
  have he : Real.exp (-Real.log x / s) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_iff₀ (by linarith : 0 < s)).mpr (by unfold s; linarith))
  refine (hin.2 s hs).trans ?_
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ C * s * x from
    mul_nonneg (mul_nonneg hC.le (by linarith)) hx) using 1
  unfold s
  ring

/-- The diagonal and sectional estimates on the missing part, before averaging. -/
def SectionInput (C : ℝ) (K : Set (V n)) (x : ℝ) : Prop :=
  let H := score (Q n \ K)
  (∑ i, max 0 (-H i i)) ≤ C * x ∧
  ∀ s, block H s ^ 2 ≤ block H s * (x + frob H) *
    (C * ((∑ i, if s i = false then H i i else 0) + (C + 1) * x))

/-- Absolute parameters, common to all dimensions of the lift. -/
structure Params where
  D : ℝ
  C : ℝ
  c : ℝ
  posD : 0 < D
  posC : 0 < C
  posc : 0 < c
  small : D ≤ 1/32
  absorb : C^2 * D ≤ 1/2

namespace Params

variable (p : Params)

def localC := exteriorC p.C p.c + 2 * p.C * Real.exp 1
def gapC := 4 * p.C + 1
def tvC := exteriorC p.C p.c + p.gapC * (exteriorC p.C p.c + (2 * p.C + 1))

theorem localC_pos : 0 < p.localC :=
  add_pos_of_nonneg_of_pos (exteriorC_nonneg p.posC.le)
    (mul_pos (mul_pos (by norm_num) p.posC) (Real.exp_pos _))
theorem gapC_pos : 0 < p.gapC := by unfold gapC; linarith [p.posC]
theorem tvC_pos : 0 < p.tvC := by
  have he := exteriorC_nonneg (c := p.c) p.posC.le
  have hg := p.gapC_pos
  have hc := p.posC
  unfold tvC
  positivity

def Slices : Prop := ∀ {N : ℕ} (L : Set (V N)), Body L → volume.real L = 2 ^ N →
  tv (uniform L) (cube N) < p.D → SliceInput p.C p.c L (tv (uniform L) (cube N))

def Omitted : Prop := ∀ (m k : ℕ), 1 ≤ m → ∀ (L : Set (V (m+k))),
  Body L → volume.real L = 2 ^ (m+k) → tv (uniform L) (cube (m+k)) < p.D →
  OmittedInput p.C m k L (tv (uniform L) (cube (m+k)))

def Sections : Prop := ∀ {N : ℕ} (L : Set (V N)), Body L → volume.real L = 2 ^ N →
  tv (uniform L) (cube N) < p.D → SectionInput p.C L (tv (uniform L) (cube N))

theorem outside (h : p.Slices) (hK : Body K) (hv : volume.real K = 2 ^ n)
    (hx : tv (uniform K) (cube n) < p.D) :
    frob (score (K \ Q n)) ≤ exteriorC p.C p.c * tv (uniform K) (cube n) ∧
    (score (K \ Q n)).trace ≤ exteriorC p.C p.c * tv (uniform K) (cube n) :=
  exterior hK p.posC p.posc (tv_nonneg _ _) (hx.le.trans p.small)
    ((mul_le_mul_of_nonneg_left hx.le (sq_nonneg _)).trans p.absorb) (h _ hK hv hx)

theorem raw_body (h : p.Slices) (ho : p.Omitted) (hn : 1 ≤ n)
    {k : ℕ} {L : Set (V (n+k))} (hL : Body L) (hv : volume.real L = 2 ^ (n+k))
    (hx : tv (uniform L) (cube (n+k)) < p.D) :
    frob (topBlock (n := n) (score L)) ≤ p.localC * loss n (tv (uniform L) (cube (n+k))) := by
  have hx0 := tv_nonneg (uniform L) (cube (n+k))
  have hx1 := tv_le_one hL.isLaw (cube_isLaw _)
  have he := (topBlock_le (n := n) _).trans (p.outside h hL hv hx).1
  have hm := omitted p.posC hx0 hx1 (ho n k hn L hL hv hx)
  rw [score_diff hL, localC, add_mul]
  refine (frob_sub_le (topBlock (n := n) (score (L \ Q (n+k))))
    (topBlock (n := n) (score (Q (n+k) \ L)))).trans (add_le_add ?_ hm)
  exact he.trans (mul_le_mul_of_nonneg_left (loss_ge hn hx0 hx1) (exteriorC_nonneg p.posC.le))

theorem signed_body (h : p.Slices) (hs : p.Sections) (hK : Body K)
    (hv : volume.real K = 2 ^ n) (hx : tv (uniform K) (cube n) < p.D) :
    frob (score K) ≤ p.gapC * G (uniform K) + p.tvC * tv (uniform K) (cube n) := by
  have ho := p.outside h hK hv hx
  have ht := trace_gap hK hv
  obtain ⟨ha, hb⟩ := hs _ hK hv hx
  have hm := missing_matrix p.posC.le (tv_nonneg _ _) ha hb
  rw [score_diff hK]
  refine (frob_sub_le _ _).trans ((add_le_add ho.1 hm).trans ?_)
  unfold tvC gapC
  have hc := p.posC
  have h1 := mul_le_mul_of_nonneg_left (ht.trans (add_le_add_right ho.2 _))
    (show 0 ≤ 4 * p.C + 1 by positivity)
  linarith only [h1]

end Params

namespace Potential

variable {f : Density n} (P : Potential f)

/-- The rescaled cube lift in the actual space of dimension n+k. -/
def lift (k : ℕ) : Set (V (n+k)) := {y |
  let x : V n := fun i => y (Fin.castAdd k i)
  0 < f x ∧ P.W x ≤ k ∧ ∀ j : Fin k, |y (Fin.natAdd n j)| ≤
    P.height k x / Real.rpow (P.mass k / 2 ^ n) (1 / (k : ℝ))}

/-- Geometric facts about a single lift. These are finite-dimensional
Fubini and change-of-variables identities. No convergence estimates occur here. -/
structure FiberIdentities (k : ℕ) : Prop where
  body : Body (P.lift k)
  volume_eq : volume.real (P.lift k) = 2 ^ (n+k)
  nested : tv (uniform (P.lift k)) (cube (n+k)) = tv (P.horiz k) (cube n)
  projection : topBlock (n := n) (raw (uniform (P.lift k))) = P.mean2 k
  determinant : ((3 : ℝ) • cov (uniform (P.lift k))).det =
    3 ^ n * (P.sigma k).det * P.vertical k ^ k / (P.mass k / 2 ^ n)^2

theorem FiberIdentities.top {k : ℕ} (h : P.FiberIdentities k) :
    topBlock (n := n) (score (P.lift k)) = (3 : ℝ) • P.mean2 k - 1 := by
  rw [score_raw h.body h.volume_eq, ← h.projection]
  ext i j
  simp [topBlock, Matrix.one_apply]

theorem FiberIdentities.gap {k : ℕ} (h : P.FiberIdentities k) (hk : 0 < k) :
    G (uniform (P.lift k)) = P.liftGap k := by
  have hd := (h.body.isLaw.cov_posDef.smul (by norm_num : (0 : ℝ) < 3)).det_pos.ne'
  rw [h.determinant] at hd
  have hm : P.mass k ≠ 0 := by intro he; simp [he] at hd
  have hs : (P.sigma k).det ≠ 0 := by intro he; simp [he] at hd
  have hv : P.vertical k ≠ 0 := by intro he; simp [he, hk.ne'] at hd
  rw [gap_uniform h.body h.volume_eq, h.determinant, liftGap,
    Real.log_div (mul_ne_zero (mul_ne_zero (by positivity) hs) (pow_ne_zero k hv)) (by positivity),
    Real.log_mul (mul_ne_zero (by positivity) hs) (pow_ne_zero k hv),
    Real.log_mul (by positivity) hs, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div hm (by positivity), Real.log_pow,
    show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  ring

end Potential

def LiftGeometry : Prop := ∀ {m : ℕ} {g : Density m} (P : Potential g),
  ∀ᶠ k in atTop, P.FiberIdentities k

namespace Params

variable (p : Params) {f : Density n}

theorem raw_law (hs : p.Slices) (ho : p.Omitted) (hg : LiftGeometry) (hn : 1 ≤ n)
    (hf : IsLaw f) (hc : Centered f) (hx : tv f (cube n) < p.D) :
    covError f ≤ p.localC * loss n (tv f (cube n)) := by
  obtain ⟨P⟩ := Potential.exists_potential hf
  have hlim := ((continuous_loss n).continuousAt.tendsto.comp P.tv_limit).const_mul p.localC
  apply le_of_tendsto_of_tendsto (P.raw_limit hc) hlim
  filter_upwards [hg P, P.tv_limit.eventually (gt_mem_nhds hx)] with k hL htv
  have h := p.raw_body hs ho hn hL.body hL.volume_eq (hL.nested.trans_lt htv)
  rw [hL.top P, hL.nested] at h
  exact h

theorem signed_law (hs : p.Slices) (ho : p.Sections) (hg : LiftGeometry)
    (hf : IsLaw f) (hc : Centered f) (hx : tv f (cube n) < p.D) :
    covError f ≤ p.gapC * G f + p.tvC * tv f (cube n) := by
  obtain ⟨P⟩ := Potential.exists_potential hf
  have hlim := ((P.gap_limit hc).const_mul p.gapC).add (P.tv_limit.const_mul p.tvC)
  apply le_of_tendsto_of_tendsto (P.raw_limit hc) hlim
  filter_upwards [hg P, P.tv_limit.eventually (gt_mem_nhds hx), eventually_gt_atTop 0]
    with k hL htv hk
  have h := p.signed_body hs ho hL.body hL.volume_eq (hL.nested.trans_lt htv)
  have hh := (topBlock_le (n := n) _).trans h
  rw [hL.top P, hL.nested, hL.gap P hk] at hh
  exact hh

end Params

end Match
end Diagonal

