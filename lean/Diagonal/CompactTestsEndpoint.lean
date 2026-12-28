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

theorem endpoint (D : Diagonal.Paths.Row f i s e) :
    ∃ t ∈ band, D.r t + D.r (-t) ≤ 64*e := by
  let g := fun t => line t * D.r t
  have hi : Integrable g := D.integrable
  have hj : Integrable (fun t => g (-t)) := hi.comp_neg
  have hn (x) : 0 ≤ g x := mul_nonneg (by unfold line; split <;> norm_num) (D.nn _)
  let W := fun t => g t + g (-t)
  have hw : Integrable W := hi.add hj
  have h1 : (∫ t in band, W t) ≤ 2*e := by
    refine (setIntegral_le_integral hw (Eventually.of_forall fun x =>
      add_nonneg (hn x) (hn (-x)))).trans ?_
    have hsize : (∫ t, g t) ≤ e := D.size
    unfold W
    rw [integral_add hi hj,integral_neg_eq_self]
    linarith only [hsize]
  by_contra! he
  have h2 (t) (ht : t ∈ band) : 0 < W t - 32*e := by
    have hu : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simp only [W,g,line,abs_neg,ite_eq_left hu]
    linarith only [he t ht]
  have h3 : ∀ᵐ t ∂volume.restrict band, 0 ≤ W t - 32*e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (h2 t ht).le
  have h4 : (∫ t in band, W t - 32*e) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae h3)
    rw [integral_sub hw.integrableOn (int_const _),setIntegral_const,smul_eq_mul,
      show volume.real band = 1/8 by norm_num [band,Real.volume_real_Ioo]]
    linarith only [h1,D.e_nn]
  have ha := (integral_eq_zero_iff_of_nonneg_ae h3
    (hw.integrableOn.sub (int_const _))).mp h4
  have hm : volume band ≠ 0 := by norm_num [band,Real.volume_Ioo]
  have : NeZero (volume.restrict band : Measure ℝ) :=
    ⟨fun h => hm (Measure.restrict_eq_zero.mp h)⟩
  obtain ⟨x,hx,hy⟩ := ((ae_restrict_mem (μ := volume) (show MeasurableSet band from
    measurableSet_Ioo)).and ha).exists
  exact (h2 x hx).ne' hy

def delta (D : Diagonal.Paths.Row f i s e) (t : ℝ) : V n := D.M t - D.M (-t)

theorem selected (D : Diagonal.Paths.Row f i s e) (hs : 1 ≤ s)
    (hc : Chords D C) (he : e ≤ 1/128) :
    ∃ t ∈ band, t ∈ D.S.I ∧ -t ∈ D.S.I ∧
      N (delta D t)^2 ≤ 8 * N D.slope ^ 2 + 14000000 * (s*e)^2 := by
  obtain ⟨t,ht,hcost⟩ := endpoint D
  have h1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hp : t ∈ D.S.I := by
    by_contra hh
    linarith [D.outside _ h1 hh,D.nn (-t)]
  have hm : -t ∈ D.S.I := by
    by_contra hh
    linarith [D.outside (-t) (by rwa [abs_neg]) hh,D.nn t]
  refine ⟨t,ht,hp,hm,?_⟩
  have he' (v : ℝ) (hv : v ∈ D.S.I) (hr : D.r v ≤ 64*e) :
      N (D.error v)^2 ≤ 1690000 * (s*e)^2 := by
    have hh := (D.regression hs hc hv).trans
      (show 20*s*(e+D.r v) ≤ 1300*(s*e) by
        linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ s by linarith)])
    exact (pow_le_pow_left₀ (nnn _) hh 2).trans_eq (by ring)
  have hz := he' _ hp (by linarith [D.nn (-t)])
  have hz' := he' _ hm (by linarith [D.nn t])
  have hi (j : Fin n) : delta D t j ^2 ≤
      8 * D.slope j ^2 + 4 * (D.error t j ^2 + D.error (-t) j ^2) := by
    have hh : delta D t j = 2 * (t*D.slope j) + D.error t j - D.error (-t) j := by
      simp only [delta,Diagonal.Paths.Row.error,Pi.sub_apply]
      ring
    rw [hh]
    have ht' := mul_le_of_le_one_left (sq_nonneg (D.slope j))
      (show t^2 ≤ 1 by nlinarith [ht.1,ht.2])
    linarith only [ht',sq_nonneg (2*(t*D.slope j) - (D.error t j - D.error (-t) j)),
      sq_nonneg (D.error t j + D.error (-t) j)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hi j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [N_sq] at hz hz'
  rw [N_sq,N_sq]
  linarith only [h,hz,hz',sq_nonneg (s*e)]

end FromPaths
end Diagonal.CompactTests

