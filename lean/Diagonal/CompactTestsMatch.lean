-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsLinear
public import Diagonal.MatchTest
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

open Match

variable {n : ℕ} {S : Set (V n)} {h : ℝ → ℝ} {H K C : ℝ}

theorem complement_fraction (hs : S ⊆ Q n) (hc : IsClosed S) :
    fraction S + fraction (Q n \ S) = 1 := by
  have he := integral_add_compl hc.measurableSet (cube_isLaw n).integrable
  have hf : (∫ x in Sᶜ, cube n x) = fraction (Q n \ S) := by
    rw [← Retained.cube_mass sdiff_subset ((Q_body n).1.measurableSet.diff hc.measurableSet)]
    change (∫ x in Sᶜ, cube n x) = ∫ x in Q n \ S, cube n x
    rw [← integral_indicator (hc.measurableSet.compl),
      ← integral_indicator ((Q_body n).1.measurableSet.diff hc.measurableSet)]
    congr 1
    ext x
    by_cases hx : x ∈ Q n
    · by_cases hy : x ∈ S <;> simp [indicator,hx,hy]
    simp [indicator,hx,Linear.cube_off n x hx]
  rw [hf, (cube_isLaw n).mass] at he
  rw [← Retained.cube_mass hs hc.measurableSet]
  exact he

theorem retained_on (hs : S ⊆ Q n) : OnCube (uniform S) := by
  intro x hx
  exact indicator_of_notMem (fun h => hx (hs h)) _

theorem retained_pair (hs : S ⊆ Q n) (hb : Body S)
    (ha : fraction (Q n \ S) ≤ 1/32) : Pair (uniform S) (1/2) := by
  have hle := inv_anti₀ hb.volume_pos (measureReal_mono hs (Q_body _).1.measure_lt_top.ne)
  have he := uniform_tv_exit (K := S) (L := Q n) hb.isLaw (cube_isLaw n) hb.1.measurableSet hle
  have hi := integral_add_compl hb.1.measurableSet (cube_isLaw n).integrable
  rw [(cube_isLaw n).mass] at hi
  have hm : (∫ x in S, cube n x) = fraction S := Retained.cube_mass hs hb.1.measurableSet
  change tv (uniform S) (cube n) = ∫ x in Sᶜ, cube n x at he
  apply Linear.pair_of_close hb.isLaw (retained_on hs)
  unfold tv at he
  linarith only [he,hm,hi,ha,complement_fraction hs hb.1.isClosed]

theorem avg_uniform (hb : Body S) (g : Density n) :
    avg S g = fraction S * Linear.moment g (uniform S) := by
  have he : (fun x => g x * uniform S x) =
      S.indicator (fun x => g x * (volume.real S)⁻¹) := by
    ext x
    by_cases hx : x ∈ S <;> simp [uniform,hx]
  rw [avg, fraction, Linear.moment, he, integral_indicator hb.1.measurableSet,integral_mul_const]
  have := hb.volume_pos.ne'
  field_simp

theorem avg_missing (hs : S ⊆ Q n) (hb : Body S) {g : Density n} (hg : Continuous g) :
    avg (Q n \ S) g = Linear.moment g (cube n) - fraction S * Linear.moment g (uniform S) := by
  have hq : fraction (Q n) = 1 := by
    rw [fraction,volume_Q,mul_inv_cancel₀ (by positivity)]
  have he := avg_uniform (Q_body n) g
  rw [hq, one_mul] at he
  rw [cube, ← he, ← avg_uniform hb,avg,avg,avg,
    setIntegral_sdiff hb.1.measurableSet (int_c (Subset.refl _) hg) hs, sub_mul]

theorem avg_abs_le (hs : S ⊆ Q n) (hm : MeasurableSet S) {g : Density n} (hg : Continuous g)
    (hg' : ∀ x ∈ Q n, |g x| ≤ H) : |avg S g| ≤ H * fraction S := by
  have he : (∫ x in S, |g x|) ≤ ∫ _ in S, H := by
    refine integral_mono_ae (int_c hs hg.abs) (int_c hs continuous_const) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    exact hg' x (hs hx)
  rw [setIntegral_const,smul_eq_mul] at he
  rw [avg,abs_mul,abs_of_pos (show 0 < ((2:ℝ)^n)⁻¹ by positivity),fraction]
  rw [← mul_assoc, mul_comm H]
  exact mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs.trans he) (by positivity)


theorem retained_mean (hs : S ⊆ Q n) (hb : Body S) :
    3 * fraction S * meanNorm (uniform S)^2 ≤ 2 * fraction (Q n \ S) := by
  have he := Retained.mean_mass S hb.1.measurableSet
  have heq (i : Fin n) : Escape.moment (cube n) S i = fraction S * mean (uniform S) i := by
    rw [← show Linear.moment (fun x => x i) (uniform S) = mean (uniform S) i from rfl,
      ← avg_uniform hb]
    unfold Escape.moment avg
    rw [← integral_mul_const]
    exact setIntegral_congr_fun hb.1.measurableSet fun x hx => by rw [cube_eq_on (hs hx)]
  rw [Retained.cube_mass hs hb.1.measurableSet] at he
  simp only [Escape.len2,heq,mul_pow,← Finset.mul_sum] at he
  rw [meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hp : 0 < fraction S := mul_pos hb.volume_pos (by positivity)
  have he' : 1 - fraction S = fraction (Q n \ S) := by
    linarith only [complement_fraction hs hb.1.isClosed]
  rw [he'] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

theorem retained_defect (hs : S ⊆ Q n) (hb : Body S) (hC : 1 ≤ C) :
    fraction S * Z (uniform S) ≤ (score (Q n \ S)).trace + (C+1)*fraction (Q n \ S) := by
  have hi (i : Fin n) : fraction S * (1 - 3 * cov (uniform S) i i) =
      score (Q n \ S) i i + 3 * fraction S * mean (uniform S) i ^ 2 := by
    have he := avg_missing hs hb (show Continuous (fun x : V n => x i * x i) by fun_prop)
    have hh := avg_product (S := Q n \ S) sdiff_subset i i
    rw [avg_mul,Matrix.one_apply_eq,one_mul] at hh
    have hcube : Linear.moment (fun x => x i * x i) (cube n) = 1/3 := by
      have hu := Escape.cube_var n i
      rw [Linear.cov_raw (cube_isLaw _) (Linear.cube_off _),
        show mean (cube n) = 0 from cube_centered n, Pi.zero_apply, zero_mul, sub_zero] at hu
      exact hu
    rw [hcube] at he
    rw [Linear.cov_raw hb.isLaw (retained_on hs)]
    unfold Linear.moment at he
    linarith only [he,hh,complement_fraction hs hb.1.isClosed]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one] at ht
  have hm := retained_mean hs hb
  rw [meanNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hm
  have ha : 0 ≤ fraction (Q n \ S) := by unfold fraction; positivity
  unfold Z Matrix.trace
  simp only [Matrix.diag_apply]
  linarith only [ht,hm,mul_le_mul_of_nonneg_right hC ha]

theorem missing_first (t : Test h H) (hs : S ⊆ Q n) (hb : Body S) (i : Fin n) :
    |avg (Q n \ S) (fun x => x i) - avg (Q n \ S) (fun x => h (x i))| =
      fraction S * |Affinity.average (uniform S) h i - mean (uniform S) i| := by
  have he : Linear.moment (fun x => x i) (cube n) = 0 := congrFun (cube_centered n) i
  have he' : Linear.moment (fun x => h (x i)) (cube n) = 0 := t.cube_avg i
  have hn : 0 ≤ fraction S := by unfold fraction; positivity
  rw [avg_missing hs hb (continuous_apply i), avg_missing (g := fun x => h (x i)) hs hb (t.cont.comp (continuous_apply i)),
    he,he', ← abs_of_nonneg hn, ← abs_mul]
  simp only [Linear.moment,Affinity.average,mean,abs_of_nonneg hn]
  congr 1
  ring

theorem Control.match_bound (c : Control K h) (t : Test h H)
    (hC : 192 + 72 * K + 36 * (1+H) * K ≤ C) : TestBound C := by
  intro m S hs hc hv
  let M := Q m \ S
  let a := fraction M
  let R := (score M).trace + (C+1)*a
  change a ≤ R → C*R < 6 → _
  intro hr hsmall
  have hH := t.pos
  have hK := c.one
  have hC' : 192 ≤ C := by nlinarith
  have ha : 0 ≤ a := by unfold a fraction; positivity
  have hn := ha.trans hr
  have ha' : a ≤ 1/32 := by linarith only [mul_le_mul_of_nonneg_right hC' hn,hr,hsmall]
  have he : fraction S + a = 1 := complement_fraction hs hc
  have hp : 1/2 ≤ fraction S := by linarith
  have hp0 : 0 ≤ fraction S := by linarith
  have hb : Body S := by
    have hvol : 0 < volume S := by
      by_contra! hz
      have hzero : fraction S = 0 := by simp [fraction,Measure.real,nonpos_iff_eq_zero.mp hz]
      linarith
    exact ⟨(Q_body _).1.of_isClosed_subset hc hs,hv,
      (hv.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hvol⟩
  have hd : fraction S * Z (uniform S) ≤ R := retained_defect hs hb (by linarith)
  have hzn := Linear.Scalar.nonneg c.scalar hK hb.isLaw (retained_on hs)
  have hz : K * Z (uniform S) ≤ 1 := by
    have h1 : Z (uniform S) ≤ 2 * R := by
      linarith only [hd,mul_le_mul_of_nonneg_right hp hzn]
    have h2 : 12 * K ≤ C := by nlinarith
    linarith only [hsmall,mul_le_mul_of_nonneg_right h2 hn,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ K by linarith)]
  obtain ⟨hm,hq⟩ := c.compare _ hb.isLaw (retained_on hs) (retained_pair hs hb ha') hz
  refine ⟨h,1+H,t.cont,by positivity,?_,?_,?_⟩
  · intro v
    have hkn : 0 ≤ K := by linarith
    have hvv : 0 ≤ Linear.dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hh := (abs_le.mp (quadratic_bound t hb.isLaw (retained_on hs)
      (mul_nonneg hkn hzn) hq v)).1
    have hg : Continuous (fun x => Linear.test h v x ^ 2) := by
      have := t.cont
      unfold Linear.test Linear.dot
      fun_prop
    change avg M (fun x => Linear.test h v x ^ 2) ≤ C/36 * R * (∑ i, v i^2)
    rw [avg_missing hs hb hg]
    rw [cube_quadratic t] at hh ⊢
    have he' : (∑ i, v i^2) = Linear.dot v v := by simp only [Linear.dot,sq]
    rw [he']
    have hk' : 2*K ≤ C/36 := by nlinarith
    have hv' : a * variance h + K * (fraction S * Z (uniform S)) ≤ C/36 * R := by
      linarith only [mul_le_mul_of_nonneg_left c.base ha, mul_le_mul_of_nonneg_left hr hkn,
        mul_le_mul_of_nonneg_left hd hkn,mul_le_mul_of_nonneg_right hk' hn]
    have h1 := mul_le_mul_of_nonneg_right hv' hvv
    have h2 := congrArg (fun x => x * variance h * Linear.dot v v) he
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hh hp0]
  · intro i
    have hM : MeasurableSet M := (Q_body m).1.measurableSet.diff hc.measurableSet
    have h1 := avg_abs_le (S := M) sdiff_subset hM (continuous_apply i) (fun _ hx => hx i)
    have h2 := avg_abs_le (S := M) sdiff_subset hM (t.cont.comp (continuous_apply i))
      (fun _ hx => t.bdd _ (hx i))
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · simp_rw [missing_first t hs hb]
    rw [← Finset.mul_sum]
    have hk' : (1+H)*K ≤ C/36 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hm hp0
    have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ K by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show fraction S *
        (∑ i, |Affinity.average (uniform S) h i - mean (uniform S) i|) ≤ K * R by
      linarith only [h1,h2]) (show 0 ≤ 1+H by positivity)
    linarith only [h3,mul_le_mul_of_nonneg_right hk' hn]

end Diagonal.CompactTests

