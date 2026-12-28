-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsAssembly
public import Diagonal.CompactTestsCovariance
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

namespace FromPaths
open Diagonal.Paths
variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
  {s e C H B ρ κ : ℝ} {h : ℝ → ℝ}

/-- Continuous approximations from above to the middle indicator. -/
def cut (k : ℕ) (x : ℝ) := min 1 (max 0 (1 + k * (1/2 - |x|)))

theorem cut_cont (k : ℕ) : Continuous (cut k) := by unfold cut; fun_prop

theorem cut_bounds (k : ℕ) (x : ℝ) : 0 ≤ cut k x ∧ cut k x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem cut_lim (x : ℝ) : Tendsto (fun k => cut k x) atTop (𝓝 (mid x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : |x| ≤ 1/2
  · filter_upwards with k
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hx)
    exact (show mid x = 1 by rw [mid,ite_eq_left hx]).trans (min_eq_left
      (le_max_of_le_right (by linarith : (1:ℝ) ≤ 1+k*(1/2-|x|)))).symm
  have hp : 0 < |x|-1/2 := sub_pos.mpr (not_le.mp hx)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(|x|-1/2))
  filter_upwards [eventually_ge_atTop k] with j hj
  have hz := (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr hj))
  rw [mid,ite_eq_right hx,cut,max_eq_left (by linarith : 1+(j:ℝ)*(1/2-|x|) ≤ 0), min_eq_right zero_le_one]

theorem cut_diff (hf : IsLaw f) (hH : 1 ≤ H) (k : ℕ) :
    BoundedDiff f i (cut k) H := by
  have hi (x) := mul_le_of_le_one_left (hf.nonneg x) (cut_bounds k (x i)).2
  have hn (x) := mul_nonneg (cut_bounds k (x i)).1 (hf.nonneg x)
  have h1 : Affinity.average f (cut k) i ≤ 1 :=
    (integral_mono_of_nonneg (Eventually.of_forall hn) hf.integrable
      (Eventually.of_forall hi)).trans hf.mass.le
  have h2 : 0 ≤ Affinity.average f (cut k) i := integral_nonneg hn
  intro t _
  rw [Diagonal.Paths.diff,abs_le]
  constructor <;> linarith [(cut_bounds k t).1,(cut_bounds k t).2]


theorem mid_int {g : Density (n+1)} (hg : Integrable g) (i : Fin (n+1)) :
    Integrable (fun x => mid (x i) * g x) := by
  have hm : MeasurableSet (window i middle) := measurableSet_Icc.preimage (measurable_pi_apply i)
  refine (hg.indicator hm).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : |x i| ≤ 1/2 <;> simp [window,middle,lineBox,← abs_le,indicator,mid]

theorem mid_lim (hf : IsLaw f) (ho : OnCube f) (hc : Continuous h) (i j : Fin (n+1)) :
    Tendsto (fun k => mixed f (cut k) h i j) atTop (𝓝 (entry f h i j)) := by
  let A := Affinity.average f h j
  let G := fun x => (h (x j) - A) * f x
  have hi : Integrable G := Linear.continuous_int
    ((hc.comp (continuous_apply _)).sub continuous_const) hf.integrable ho
  have he : entry f h i j = ∫ x, mid (x i) * G x := by
    have h1 := mid_int (Linear.continuous_int (g := fun x => h (x j)) (hc.comp (continuous_apply j)) hf.integrable ho) i
    have h2 := (mid_int hf.integrable i).const_mul A
    have hg (x : V (n+1)) : mid (x i) * G x =
        mid (x i) * (h (x j) * f x) - A * (mid (x i) * f x) := by unfold G; ring
    simp_rw [hg]
    rw [integral_sub h1 h2, integral_const_mul]
    simp only [entry,kh,Affinity.average,A,mul_assoc]
    ring
  rw [he]
  simp only [mixed,mul_assoc]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖)
    (fun k => ((cut_cont k).comp (continuous_apply i)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi.norm (fun k => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (cut_lim (x i)).mul_const (G x))
  rw [norm_mul,Real.norm_of_nonneg (cut_bounds k _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_bounds k _).2

theorem row_bound (D : Diagonal.Paths.Row f i s e) (hs : 1 ≤ s)
    (hC : 1 ≤ C) (hc : Chords D C)
    (hf : IsLaw f) (ho : OnCube f) (hH : 1 ≤ H) (hb : D.BadMass) (hv : D.Second h H)
    (hh : Continuous h) (hl : ∀ x y, |h x - h y| ≤ H * |x-y|) (ht : D.Shift h H) :
    N (Diagonal.Paths.row (entry f h) i) ≤ coeff H C*s*e + N D.slope / 64 := by
  obtain ⟨u,hu,he⟩ := direction (Diagonal.Paths.row (entry f h) i)
  have hH0 : 0 < H := by linarith
  have lim : Tendsto (fun k => L u (Diagonal.Paths.row (mixed f (cut k) h) i))
      atTop (𝓝 (L u (Diagonal.Paths.row (entry f h) i))) :=
    tendsto_finsetSum _ fun j _ => (mid_lim hf ho hh i (i.succAbove j)).const_mul (u j)
  rw [← he]
  refine le_of_tendsto lim (Eventually.of_forall fun k => ?_)
  have h := D.mix_bound hs hC hf ho (cut_cont k) hh (cut_diff hf hH k) hH hb hv hu (b := 0)
    (mul_nonneg (show 0 ≤ 1/(64*H) by positivity) (nnn D.slope))
  simp only [zero_mul,sub_zero] at h
  rw [show N D.slope / 64 = H * (1/(64*H)*N D.slope) by field_simp]
  refine (le_abs_self _).trans (h ?_)
  intro t ht'
  have ha := D.compare hs hC hc (project_lip hh hH0.le hl hu) ht' (fun j => t*D.slope j)
  refine (abs_sub_le _ _ _).trans (add_le_add (ha.trans ?_)
    (D.shift_value hH hh ht hu (D.inside t ht').le))
  rw [mul_assoc H]
  apply mul_le_mul_of_nonneg_left _ hH0.le
  have hs0 : 0 ≤ s := by linarith
  have hr := D.regression hs hc ht'
  unfold Diagonal.Paths.Row.error at hr
  linarith only [hr,mul_nonneg hs0 (D.nn t),mul_nonneg hs0 D.e_nn,
    mul_nonneg (mul_nonneg (show 0 ≤ C by linarith) hs0) D.e_nn]

end FromPaths
end Diagonal.CompactTests

