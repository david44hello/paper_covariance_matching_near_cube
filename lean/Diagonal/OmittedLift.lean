-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.MatchTest
public import Diagonal.Omitted

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open Match Match.Potential
variable {n : ℕ} {f : Density n}

def testEntry (i j : Fin n) (x : V n) := 3 * (x i * x j) - (1 : Mat n) i j

def externalError (f : Density n) : Mat n :=
  Matrix.of fun i j => ∫ x, testEntry i j x * max (f x - cube n x) 0

theorem int_entry (hf : IsLaw f) (i j : Fin n) :
    Integrable (fun x => testEntry i j x * f x) := by
  have h := LogConcaveEntropy278.Affine.integrable_coord_mul
    hf.asLogLaw.law hf.finiteMoments i j
  refine ((h.const_mul 3).sub (hf.integrable.const_mul ((1 : Mat n) i j))).congr ?_
  filter_upwards with x
  simp only [Pi.sub_apply,testEntry]
  ring

theorem int_ext (hf : IsLaw f) (i j : Fin n) :
    Integrable (fun x => testEntry i j x * max (f x - cube n x) 0) := by
  refine (int_entry hf i j).abs.mono'
    ((show Continuous (testEntry i j) by unfold testEntry; fun_prop).aestronglyMeasurable.mul
      (hf.integrable.sub (cube_isLaw n).integrable).pos_part.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg x),
    abs_of_nonneg (le_max_right (f x - cube n x) 0)]
  exact mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ ((cube_isLaw n).nonneg x)) (hf.nonneg x)) (abs_nonneg _)

theorem ext_body {K : Set (V n)} (hk : Body K) (hv : volume.real K = 2^n) :
    externalError (uniform K) = score (K \ Q n) := by
  ext i j
  simp only [externalError, Matrix.of_apply, score, testEntry]
  rw [← integral_indicator (hk.1.measurableSet.diff (Q_body n).1.measurableSet)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K <;> by_cases hy : x ∈ Q n <;>
    simp [indicator,uniform,cube,hx,hy,hv,volume_Q]

theorem nested_positive {α : Type*} [MeasureSpace α] {u v : α → ℝ}
    (hu : Integrable u) (hv : Integrable v)
    (ho : (∀ x, u x ≤ v x) ∨ (∀ x, v x ≤ u x)) :
    (∫ x, max (u x - v x) 0) = max ((∫ x, u x) - ∫ x, v x) 0 := by
  rw [← integral_sub hu hv]
  rcases ho with h|h
  · have he (x) : max (u x - v x) 0 = 0 := max_eq_right (sub_nonpos.mpr (h x))
    simp_rw [he, integral_zero, max_eq_right (integral_nonpos (fun x => sub_nonpos.mpr (h x)))]
  · have he (x) : max (u x - v x) 0 = u x - v x := max_eq_left (sub_nonneg.mpr (h x))
    simp_rw [he, max_eq_left (integral_nonneg (fun x => sub_nonneg.mpr (h x)))]

/-- The horizontal projection of the exterior part is exactly the positive
part of the difference of the projected densities. -/
theorem ext_projection (P : Potential f) {k : ℕ} (hk : 0 < k) (hm : 0 < P.mass k) :
    topBlock (n := n) (score (P.lift k \ Q (n+k))) = externalError (P.horiz k) := by
  have hL := P.lift_body hk hm
  rw [← ext_body hL (P.lift_volume hk hm)]
  have hu := hL.isLaw.integrable
  rw [P.U_eq hk hm] at hu
  have h1 : Integrable (fun z : V n × V k => P.U k (joinV n k z))
      (volume.prod volume) := (join_volume n k).integrable_comp_of_integrable hu
  have h2 : Integrable (fun z : V n × V k => cube (n+k) (joinV n k z))
      (volume.prod volume) := (join_volume n k).integrable_comp_of_integrable (cube_isLaw _).integrable
  ext i j
  have hi := int_ext hL.isLaw (Fin.castAdd k i) (Fin.castAdd k j)
  simp only [topBlock, Matrix.submatrix_apply, externalError, Matrix.of_apply]
  rw [split_integral (n := n) (k := k) hi, P.U_eq hk hm]
  apply integral_congr_ae
  filter_upwards [h1.prod_right_ae,h2.prod_right_ae] with x hx hy
  have he (y : V k) :
      testEntry (Fin.castAdd k i) (Fin.castAdd k j) (joinV n k (x,y)) = testEntry i j x := by
    simp [testEntry,Matrix.one_apply]
  simp_rw [he,integral_const_mul]
  rw [nested_positive hx hy (P.fiber_order x k),P.marginal hk hm,cube_marginal]

theorem ext_convergence (P : Potential f) (hf : IsLaw f) :
    Tendsto (fun k => externalError (P.horiz k)) atTop (𝓝 (externalError f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [externalError, Matrix.of_apply]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * |testEntry i j x * f x|)
  · refine Eventually.of_forall fun k => ?_
    exact ((show Continuous (testEntry i j) by unfold testEntry; fun_prop).aestronglyMeasurable.mul
      (((P.horiz_meas k).aestronglyMeasurable.sub
        (cube_isLaw n).integrable.aestronglyMeasurable).sup aestronglyMeasurable_const))
  · filter_upwards [P.horiz_bound] with k hk
    filter_upwards with x
    have hnn := (hk x).1
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg x),
      abs_of_nonneg (le_max_right (P.horiz k x - cube n x) 0)]
    rw [mul_left_comm (2:ℝ) |testEntry i j x|]
    exact mul_le_mul_of_nonneg_left (max_le
      ((sub_le_self _ ((cube_isLaw n).nonneg x)).trans (hk x).2)
      (hnn.trans (hk x).2)) (abs_nonneg _)
  · exact (int_entry hf i j).abs.const_mul _
  · exact ae_of_all _ fun x =>
      (((P.horiz_limit x).sub_const (cube n x)).max tendsto_const_nhds).const_mul _

theorem exterior_bound {p : Params} (hs : p.Slices) (hf : IsLaw f)
    (ht : tv f (cube n) < p.D) :
    frob (externalError f) ≤ exteriorC p.C p.c * tv f (cube n) := by
  obtain ⟨P⟩ := exists_potential hf
  have hc : Continuous (frob (n := n)) := by unfold frob; fun_prop
  refine le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp (ext_convergence P hf))
    ((P.tv_limit).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0,P.mass_limit.eventually_const_lt P.pos,
    P.tv_limit.eventually_lt_const ht] with k hk hm hv
  have he := (p.outside hs (P.lift_body hk hm) (P.lift_volume hk hm)
    (by rw [P.lift_tv hk hm]; exact hv)).1
  rw [P.lift_tv hk hm] at he
  change frob (externalError (P.horiz k)) ≤ _
  rw [← ext_projection P hk hm]
  exact (topBlock_le _).trans he

end Transition
end Diagonal
