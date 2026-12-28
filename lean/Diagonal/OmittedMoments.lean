-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.OmittedLift
public import Diagonal.StrictTail

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
open Match
variable {n : ℕ} {f : Density n} {u : V n}

def testQuad (u x : V n) := 3 * (∑ i, u i * x i) ^ 2 - 1
def bilinear (M : Mat n) (u : V n) := ∑ i, ∑ j, u i * M i j * u j

theorem testQuad_eq (hu : Signed u) (hn : 0 < n) (x : V n) :
    testQuad u x = ∑ i, ∑ j, u i * testEntry i j x * u j := by
  have hI : (∑ i, ∑ j, u i * (1 : Mat n) i j * u j) = 1 := by
    simpa [Matrix.one_apply,pow_two] using (signed_sq hu hn)
  rw [testQuad, ← hI, sq, Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold testEntry
    ring

theorem testQuad_integral (hu : Signed u) (hn : 0 < n)
    (hi : ∀ i j, Integrable (fun x => testEntry i j x * f x)) :
    Integrable (fun x => testQuad u x * f x) ∧
    (∫ x, testQuad u x * f x) =
      bilinear (Matrix.of (fun i j => ∫ x, testEntry i j x * f x)) u := by
  let W (i j : Fin n) (x : V n) := u i * (testEntry i j x * f x) * u j
  have ht (i j : Fin n) : Integrable (W i j) := ((hi i j).const_mul _).mul_const _
  have hi' (i : Fin n) : Integrable (fun x => ∑ j, W i j x) :=
    integrable_finsetSum _ fun j _ => ht i j
  have he (x : V n) : testQuad u x * f x = ∑ i, ∑ j, W i j x := by
    simp only [testQuad_eq hu hn, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold W
      ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hi' i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  unfold bilinear
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  exact Finset.sum_congr rfl fun j _ => by
    unfold W
    rw [Matrix.of_apply,integral_mul_const,integral_const_mul]

theorem center_test (hf : IsLaw f) (hc : Centered f) (hu : Signed u) (hn : 0 < n) :
    (∫ x, testQuad u x * f x) = 3 * projVar f u - 1 := by
  have h (i j : Fin n) :
      (∫ x, testEntry i j x * f x) = 3 * cov f i j - (1:Mat n) i j := by
    have hi := LogConcaveEntropy278.Affine.integrable_coord_mul
      hf.asLogLaw.law hf.finiteMoments i j
    simp only [testEntry,sub_mul,mul_assoc (3:ℝ)]
    rw [integral_sub (hi.const_mul 3) (hf.integrable.const_mul _),integral_const_mul,
      integral_const_mul,hf.mass,cov,Matrix.of_apply,show mean f = 0 from hc,mul_one]
    simp only [sub_zero]
  rw [(testQuad_integral hu hn (int_entry hf)).2, bilinear, projVar]
  have hI : (∑ i, ∑ j, u i * (1 : Mat n) i j * u j) = 1 := by
    simpa [Matrix.one_apply,pow_two] using (signed_sq hu hn)
  rw [← hI]
  simp only [Matrix.of_apply,h, Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cube_test (hu : Signed u) (hn : 0 < n) :
    (∫ x, testQuad u x * cube n x) = 0 := by
  rw [center_test (cube_isLaw n) (cube_centered n) hu hn,projVar,cube_cov]
  simp only [Matrix.diagonal_apply,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ,ite_true]
  rw [sub_eq_zero,Finset.mul_sum]
  refine Eq.trans ?_ (signed_sq hu hn)
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The normalized omitted moment differs from the directional variance
loss by the exterior quadratic error and the missing mass. -/
theorem missing_identity (hf : IsLaw f) (hc : Centered f)
    (ht : 0 < tv f (cube n)) (ht' : tv f (cube n) < 1) (hu : Signed u) (hn : 0 < n) :
    2 * entropyScale (tv f (cube n)) * missingSecond f u =
      1 - 3 * projVar f u + bilinear (externalError f) u + tv f (cube n) := by
  let η := tv f (cube n)
  let L := Real.log (1 / η)
  have hL : 0 < L := Real.log_pos (one_lt_one_div ht ht')
  let W := fun x => max (f x - cube n x) 0
  obtain ⟨hi,he⟩ := testQuad_integral (f := W) hu hn (int_ext hf)
  have hj := (testQuad_integral hu hn (int_entry hf)).1
  have hk := (testQuad_integral hu hn (int_entry (cube_isLaw n))).1
  have hw : (∫ x, testQuad u x * W x) = bilinear (externalError f) u := he
  rw [missingSecond,omitted_integral hf,← integral_const_mul,← hw,
    ← neg_sub (3 * projVar f u) 1, ← center_test hf hc hu hn,
    ← show η = tv f (cube n) from rfl]
  have heq (x : V n) :
      2 * entropyScale η * (normalizedProj f u x ^ 2 * omitted f x) =
        testQuad u x * cube n x - testQuad u x * f x +
        testQuad u x * W x + η * omitted f x := by
    have he' : max (cube n x - f x) 0 = cube n x - f x + W x := by
      unfold W
      rcases le_total (f x) (cube n x) with h|h
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
        ring
    have ht0 : 0 < η := ht
    simp only [entropyScale,normalizedProj,omitted,he',div_pow,sq_abs, testQuad]
    change 2 * (η*L) * (_ / Real.sqrt (2 / 3 * L)^2 * (_ / η)) = _
    rw [Real.sq_sqrt (by positivity)]
    rw [← show η = tv f (cube n) from rfl]
    field_simp
    ring
  simp_rw [heq]
  have hsub := hk.sub' hj
  have hadd : Integrable (fun x => testQuad u x * cube n x - testQuad u x * f x + testQuad u x * W x) :=
    hsub.add hi
  rw [integral_add hadd ((omitted_int hf).const_mul η), integral_const_mul,
    omitted_mass hf ht, integral_add hsub hi, integral_sub hk hj, cube_test hu hn]
  ring


theorem missing_bound {p : Params} (hs : p.Slices) (hf : IsLaw f) (hc : Centered f)
    (ht : 0 < tv f (cube n)) (ht' : tv f (cube n) < 1) (hD : tv f (cube n) < p.D)
    (hu : Signed u) (hn : 0 < n) :
    |(1 - 3 * projVar f u) / (2 * entropyScale (tv f (cube n))) - missingSecond f u| ≤
      ((exteriorC p.C p.c + 1)/2) / Real.log (1/tv f (cube n)) := by
  let η := tv f (cube n)
  let L := Real.log (1/η)
  let C := exteriorC p.C p.c
  have hη : 0 < η := ht
  have hL : 0 < L := Real.log_pos (one_lt_one_div ht ht')
  have he := missing_identity hf hc ht ht' hu hn
  have he' : |bilinear (externalError f) u| ≤ C * η := by
    have hb := RankOne.bilinear_le (externalError f) u u
    rw [signed_sq hu hn,one_mul,Real.sqrt_one,mul_one] at hb
    exact hb.trans (exterior_bound hs hf hD)
  have hpos : 0 < 2 * (η * L) := by positivity
  change |(1 - 3 * projVar f u) / (2 * (η*L)) - missingSecond f u| ≤ ((C+1)/2)/L
  change 2 * (η*L) * missingSecond f u = 1 - 3 * projVar f u +
    bilinear (externalError f) u + η at he
  have hfrac : (1 - 3 * projVar f u) / (2 * (η*L)) - missingSecond f u =
      (1 - 3 * projVar f u - 2 * (η*L)*missingSecond f u) / (2 * (η*L)) := by
    conv_rhs => rw [sub_div,mul_div_cancel_left₀ _ hpos.ne']
  rw [hfrac,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  have halg : ((C+1)/2)/L * (2*(η*L)) = (C+1)*η := by field_simp
  rw [halg,abs_le]
  constructor <;> linarith only [he,(abs_le.mp he').1,(abs_le.mp he').2,hη]

theorem moments_of_slices {p : Params} (hs : p.Slices) : Moments := by
  intro b f _ hf A hA u hu
  obtain ⟨hsmall,hg⟩ := near_law hf hA
  have hlog := CapScale.log_inv_atTop hsmall
  have hl : Tendsto (fun n =>
      ((exteriorC p.C p.c + 1)/2) / Real.log (1 / eta (reframe f A) n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hf.1,hu,hg,hsmall.1,hsmall.2.eventually_lt_const p.posD,
    eventually_gt_atTop 0] with n hn hu' hg' h1 hD hn'
  rw [sub_zero,Real.norm_eq_abs]
  exact missing_bound hs hg'.1 (map_centered (A n) hn.1 hn.2.1) hg'.2 h1.2 hD hu' hn'

end Transition
end Diagonal
