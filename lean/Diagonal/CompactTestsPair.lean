-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsDet
public import Diagonal.CompactTestsRatio
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {n : ℕ} {f : Density (n+1)} {i j : Fin (n+1)}
variable {F : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {H A d t : ℝ}

abbrev band := Ioo (5/8:ℝ) (3/4)

/-- A two-coordinate projection on the fixed interior box. All densities
except exp(-F) are relative to Lebesgue measure. The slice law outside
the specified parameter interval can be chosen arbitrarily. -/
structure Projection (f : Density (n+1)) (i j : Fin (n+1)) (F : ℝ → ℝ → ℝ) where
  patch : Patch F
  restrict : ∀ u v : ℝ → ℝ, Continuous u → Continuous v →
    (∫ x, (mid (x i) * u (x i)) * (mid (x j) * v (x j)) * f x) = pairMoment F u v
  slice : ℝ → Slice
  positive : ∀ y, 0 ≤ (slice 0).p y
  total : (∫ y, (slice 0).p y) = 1
  factor : ∀ x, |x| ≤ 3/4 → ∀ y, |y| ≤ 13/16 →
    marginal f i x * (slice x).p y = density F x y
  midpoint : ∀ x ∈ band, ∀ u ∈ Ioo (slice x).l (slice x).r,
    ∀ v ∈ Ioo (slice (-x)).l (slice (-x)).r,
      (marginal f i x * (slice x).p u) * (marginal f i (-x) * (slice (-x)).p v) ≤
        (marginal f i 0 * (slice 0).p ((u+v)/2))^2

theorem Test.cut (T : Test h H) (x : ℝ) : mid x * h x = h x := by
  unfold mid
  split
  · exact one_mul _
  · rw [zero_mul,T.support x (by linarith)]

theorem lower_mid (p : Patch F) : Real.exp (-1) / 4 ≤ pairMoment F 1 1 := by
  let k := Real.exp (-1) / 4
  have he : (∫ _ in middle, k) = k := by
    rw [setIntegral_const,smul_eq_mul]
    norm_num [middle,lineBox,Real.volume_real_Icc]
  refine he.ge.trans (setIntegral_mono_on (int_mid continuous_const)
    (int_mid ((show Continuous (1 : ℝ → ℝ) from continuous_const).mul
      (row_cont p continuous_const))) measurableSet_Icc ?_)
  intro x hx
  simp only [Pi.one_apply,one_mul]
  refine he.ge.trans (setIntegral_mono_on (int_mid continuous_const)
    (int_mid ((show Continuous (1 : ℝ → ℝ) from continuous_const).mul
      (Joint.fiber (density_joint p) x))) measurableSet_Icc ?_)
  intro y hy
  simp only [Pi.one_apply,one_mul]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (abs_le.mp (p.bdd x (mid_outer hx) y (mid_outer hy))).2)) (by norm_num)

theorem Projection.rectangle (q : Projection f i j F) (T : Test h H) :
    Real.exp (-1) / 4 ≤ raw f mid i j ∧
    |raw f h i j * raw f mid i j - kh f h i j * kh f h j i| ≤
      (H^2 * (8 * Real.exp 2)) * Real.sqrt (energy F * energy (fun x y => F y x)) := by
  have ho : Continuous (1 : ℝ → ℝ) := continuous_const
  have h1 := q.restrict 1 1 ho ho
  have h2 := q.restrict h h T.cont T.cont
  have h3 := q.restrict 1 h ho T.cont
  have h4 := q.restrict h 1 T.cont ho
  simp only [T.cut,Pi.one_apply,mul_one] at h1 h2 h3 h4
  rw [show kh f h j i = pairMoment F h 1 by
        unfold kh
        simpa only [mul_comm (h _) (mid _)] using h4,
      raw,raw,kh,h1,h2,h3,mul_comm (pairMoment F 1 h)]
  exact ⟨lower_mid q.patch,det_bound q.patch T⟩

theorem density_log {x y : ℝ} :
    Real.log (density F x y) = -F x y - Real.log 4 := by
  rw [density,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]

theorem ratio_log {p q u v m : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < m) :
    Real.log (m / Real.sqrt (p*q) / Real.sqrt (u*v)) =
    Real.log m - (Real.log (p*u) + Real.log (q*v))/2 := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_div hm.ne' (by positivity),
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul hp.ne' hq.ne', Real.log_mul hu.ne' hv.ne', Real.log_mul hp.ne' hu.ne',
    Real.log_mul hq.ne' hv.ne']
  ring

theorem Projection.chord (q : Projection f i j F) (E : Expansion (marginal f i) A d)
    (hd : A*d ≤ 1/8) (ht : t ∈ band) {β : ℝ}
    (hb : ((q.slice t).mean - (q.slice (-t)).mean)^2 ≤ β) :
    Nonempty (Chord F (8*A*d) β) := by
  have ht' : |t| ≤ 3/4 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  have ht'' : |-t| ≤ 3/4 := by rwa [abs_neg]
  let w := marginal f i
  let M := Real.sqrt (w t * w (-t))
  have hp : 0 < w t := (marginal_lower E ht' hd).1
  have hn : 0 < w (-t) := (marginal_lower E ht'' hd).1
  have h0 : 0 < w 0 := (marginal_lower E (by norm_num : |(0:ℝ)| ≤ 3/4) hd).1
  have hM : 0 < M := Real.sqrt_pos.mpr (mul_pos hp hn)
  let m := fun y => w 0 * (q.slice 0).p y / M
  refine ⟨⟨t,ht.1,ht.2,q.slice t,q.slice (-t),hb,m,
    fun y => div_nonneg (mul_nonneg h0.le (q.positive y)) hM.le,
    (((q.slice 0).int.const_mul _).div_const _),?_,?_,?_⟩⟩
  · unfold m
    rw [integral_div,integral_const_mul,q.total,mul_one]
    exact marginal_ratio E ht' hd
  · intro u hu v hv
    unfold m
    rw [le_div_iff₀ hM]
    apply le_of_sq_le_sq _ (mul_nonneg h0.le (q.positive _))
    rw [mul_pow,Real.sq_sqrt (mul_pos ((q.slice t).pos _ hu)
      ((q.slice (-t)).pos _ hv)).le,show M^2 = w t*w (-t) from Real.sq_sqrt (by positivity)]
    unfold w
    linarith only [q.midpoint t ht u hu v hv]
  intro u hu v hv hu' hv'
  have hy : |(u+v)/2| ≤ 13/16 := by
    rw [abs_le] at hu' hv' ⊢
    constructor <;> linarith
  have hm : 0 < w 0 * (q.slice 0).p ((u+v)/2) := by
    unfold w
    rw [q.factor 0 (by norm_num) _ hy]
    unfold density
    positivity
  unfold m M
  rw [ratio_log hp hn ((q.slice t).pos _ hu) ((q.slice (-t)).pos _ hv) hm]
  unfold w
  rw [q.factor _ ht' _ hu', q.factor _ ht'' _ hv',q.factor 0 (by norm_num) _ hy,
    density_log,density_log,density_log]
  ring

end Diagonal.CompactTests

