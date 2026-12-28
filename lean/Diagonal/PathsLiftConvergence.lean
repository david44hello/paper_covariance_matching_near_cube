-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftScalar
public import Diagonal.PathsLiftConcave
public import Diagonal.PathsLiftFibers
public import Diagonal.PathsTail
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable (P : Potential f) (i : Fin (n+1))

theorem compare_mass (ho : OnCube f) (hk : 0 < k) (t : ℝ) :
    P.M * marginal f i t ≤ mass P i k t + 4/k * 2^n := by
  have hq := (Q_body n).1
  have hv : Integrable ((Q n).indicator (fun _ => (4:ℝ)/k)) := (integrableOn_const (C := 4/(k:ℝ)) hq.measure_lt_top.ne).integrable_indicator
    hq.measurableSet
  have hg := (box_density P i ho hk t).int
  have hf := ((OneDim.Projection.box_of_law P.law ho).slice i t).int
  have h (x : V n) : P.M * sectionAt f i t x ≤ density P i k t x +
      (Q n).indicator (fun _ => 4/(k:ℝ)) x := by
    by_cases hx : x ∈ Q n
    · rw [indicator_of_mem hx]
      linarith only [density_gap P i hk t x]
    have hz : sectionAt f i t x = 0 := ho _ (fun hu => hx (fun j => by simpa using hu (i.succAbove j)))
    rw [hz,mul_zero,indicator_of_notMem hx,add_zero]
    exact density_nn _ _ _ _ _
  have hh := integral_mono (hf.const_mul P.M) (hg.add hv) h
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hg hv,integral_indicator hq.measurableSet,
    setIntegral_const,smul_eq_mul,cubeVolume,mul_comm ((2:ℝ)^n)] at hh
  exact hh

theorem test_limit (ho : OnCube f) (t : ℝ) {W : V n → ℝ} (hw : Continuous W) :
    Tendsto (fun k => ∫ x, W x * density P i k t x) atTop
      (𝓝 (P.M * ∫ x, W x * sectionAt f i t x)) := by
  have hi := section_int P.law ho i t hw
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => P.M * |W x * sectionAt f i t x|) ?_ ?_ (hi.abs.const_mul _) ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (hw.measurable.mul (box_density P i ho hk t).meas).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with k hk
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (density_nn _ _ _ _ _),
      abs_of_nonneg (show 0 ≤ sectionAt f i t x from P.law.nonneg _),mul_left_comm P.M]
    exact mul_le_mul_of_nonneg_left (density_le P i hk _ _) (abs_nonneg _)
  · filter_upwards with x
    rw [mul_left_comm P.M]
    exact (P.height_limit (i.insertNth t x)).const_mul _

theorem mass_limit (ho : OnCube f) (t : ℝ) :
    Tendsto (fun k => mass P i k t) atTop (𝓝 (P.M * marginal f i t)) := by
  simpa only [one_mul,mass,marginal] using test_limit P i ho t (W := fun _ => 1) continuous_const

def Vlift (k : ℕ) (t : ℝ) := Real.log (P.M / 2) - Real.log (mass P i k t)

theorem V_limit (ho : OnCube f) {t : ℝ} (ht : 0 < marginal f i t) :
    Tendsto (fun k => Vlift P i k t) atTop (𝓝 (potential f i t)) := by
  have he : potential f i t = Real.log (P.M / 2) - Real.log (P.M*marginal f i t) := by
    rw [potential,Real.log_mul (by norm_num) ht.ne',Real.log_div P.pos.ne' (by norm_num),
      Real.log_mul P.pos.ne' ht.ne']
    ring
  rw [he]
  exact ((mass_limit P i ho t).log (mul_pos P.pos ht).ne').const_sub _

theorem horizontal_limit (ho : OnCube f) {t : ℝ} {A : Law (Fin n)}
    (ha : Represents f i t A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {B : ∀ j, Law (Fin n ⊕ Fin (N j+1))}
    (hb : ∀ j, UniformOn (body P i (N j+1) t) (B j)) :
    TestLimit (fun j => horizontalLaw (B j)) A := by
  intro F hF
  have h1 : Tendsto (fun j => N j+1) atTop atTop := (tendsto_add_atTop_nat 1).comp hN
  have hw : Continuous (fun x => F (clip x)) := hF.comp cont_clip
  have he : expect A F = (P.M * (∫ x, F (clip x) * sectionAt f i t x)) /
      (P.M * marginal f i t) := by
    have hx := ha.2 _ hw
    simp only [clip_eq,Affinity.cond,ite_eq_right ha.1.ne',← mul_div_assoc,integral_div] at hx
    rw [hx,mul_div_mul_left _ _ P.pos.ne']
  rw [he]
  have h2 := (test_limit P i ho t hw).div (mass_limit P i ho t) (mul_pos P.pos ha.1).ne'
  exact (h2.comp h1).congr' (Eventually.of_forall fun j =>
    (horizontal_eval P i ho (Nat.succ_pos _) (hb j) hF).symm)

variable {i} {R : ℝ}

theorem marginal_floor (S : Sections f i R) {l r : ℝ} (hl : l ∈ S.I) (hr : r ∈ S.I) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc l r, c ≤ marginal f i t := by
  let U := max (potential f i l) (potential f i r)
  refine ⟨Real.exp (-U) / 2,by positivity,?_⟩
  intro t ht
  have hsub := S.interval.ordConnected.out hl hr ht
  have hu : potential f i t ≤ U :=
    (S.curve.1.convex_le U).ordConnected.out
      (show l ∈ {x ∈ S.I | potential f i x ≤ U} from ⟨hl,le_max_left _ _⟩)
      (show r ∈ {x ∈ S.I | potential f i x ≤ U} from ⟨hr,le_max_right _ _⟩) ht |>.2
  have hm := (S.laws t hsub).1
  rw [potential] at hu
  have h1 := Real.exp_le_exp.mpr (show -U ≤ Real.log (2*marginal f i t) by linarith)
  rw [Real.exp_log (by positivity)] at h1
  linarith

theorem eventually_mass (ho : OnCube f) (S : Sections f i R)
    {l r : ℝ} (hl : l ∈ S.I) (hr : r ∈ S.I) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc l r, 0 < mass P i k t ∧
      P.M * marginal f i t ≤ (1+ε) * mass P i k t := by
  obtain ⟨c,hc,hh⟩ := marginal_floor S hl hr
  have h0 := P.pos
  have hv : Tendsto (fun k : ℕ => (4/(k:ℝ))*2^n) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (4:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const ((2:ℝ)^n)
  have hlow : 0 < min (P.M*c/2) (ε*(P.M*c/2)) := by positivity
  filter_upwards [eventually_gt_atTop 0,hv.eventually (gt_mem_nhds hlow)] with k hk hδ t ht
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hδ
  have h1 := compare_mass P i ho hk t
  have h2 := mul_le_mul_of_nonneg_left (hh _ ht) h0.le
  have h3 : P.M*c/2 ≤ mass P i k t := by linarith only [ha,h1,h2]
  exact ⟨lt_of_lt_of_le (by positivity) h3,by
    linarith only [hb,h1,mul_le_mul_of_nonneg_left h3 he.le]⟩

end Diagonal.Paths.Lifting
