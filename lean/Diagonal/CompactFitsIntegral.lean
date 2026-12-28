-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsDyadic
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {V g : ℝ → ℝ} {I : Set ℝ} {r : ℝ}

theorem scaled {G : ℝ → ℝ} (hg : Integrable G) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    Integrable (fun x => G (b+x/c)) ∧
    (∫ x, G (b+x/c)) = |c| * ∫ x, G x := by
  refine ⟨(hg.comp_add_left b).comp_div hc,?_⟩
  rw [Measure.integral_comp_div (fun x => G (b+x)), integral_add_left_eq_self,smul_eq_mul]

theorem pay_bound (p : Shape V d δ) (hr : 0 ≤ r) (hr' : r < 1) :
    IntegrableOn (pay p) (Icc 0 r) ∧ (∫ x in Icc 0 r, pay p x) ≤ 5*d := by
  let A := fun x : ℝ => p.U ((1+x)/2)
  let B := fun x : ℝ => p.U ((-1-x)/2)
  have aux {G : ℝ → ℝ} {c b : ℝ} (hc : |c| = 2)
      (he : ∀ t, G t = p.U (b+t/c)) :
      IntegrableOn G (Icc 0 r) ∧ (∫ x in Icc 0 r, G x) ≤ 2*d := by
    rw [show G = _ from funext he]
    obtain ⟨hi,hj⟩ := scaled p.int (show c ≠ 0 by intro h; simp [h] at hc) b
    refine ⟨hi.integrableOn,(setIntegral_le_integral hi
      (Eventually.of_forall fun x => p.nn _)).trans ?_⟩
    rw [hj,hc]
    linarith [p.bound]
  obtain ⟨hi,hj⟩ := aux (G := A) (b := 1/2) (c := 2) (by norm_num)
    (fun _ => by unfold A; congr 1; ring)
  obtain ⟨hi',hj'⟩ := aux (G := B) (b := -1/2) (c := -2) (by norm_num)
    (fun _ => by unfold B; congr 1; ring)
  have hd : IntegrableOn (fun _ => d) (Icc 0 r) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine ⟨(hd.add hi).add hi',?_⟩
  change (∫ x in Icc 0 r, d + A x + B x) ≤ 5*d
  have ha : IntegrableOn (fun x => d + A x) (Icc 0 r) := hd.add hi
  rw [integral_add ha hi',integral_add hd hi,setIntegral_const,
    Real.volume_real_Icc_of_le hr,smul_eq_mul]
  linarith only [hj,hj',mul_le_of_le_one_left p.d0 hr'.le]

theorem dist_cont (hg : Curvature I V g) (hsub : Icc (-r) r ⊆ I) (hr : 0 ≤ r) :
    ContinuousOn (distance g 0) (Icc (-r) r) := by
  have hi := (ac_mass hg (hsub (left_mem_Icc.mpr (neg_le_self hr)))
    (hsub (right_mem_Icc.mpr (neg_le_self hr))) (neg_le_self hr)).1
  have he := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hr)).mpr hi)
    (a := 0) (by rw [uIcc_of_le (neg_le_self hr)]; exact ⟨by linarith,hr⟩)
  rw [uIcc_of_le (neg_le_self hr)] at he
  rw [show distance g 0 = fun x => |∫ s in (0:ℝ)..x, speed g s| from funext (dist_eq _ _)]
  exact he.abs

theorem fourth_half (p : Shape V d δ) (h : ConvexOn ℝ unit V)
    (hg : Curvature I V g) (hsub : Icc (-r) r ⊆ I) (hr : 0 ≤ r) (hr' : r < 1) :
    (∫ t in Icc 0 r, fourth g t) ≤ 4000000 * δ^2 * d := by
  have hc := dist_cont hg hsub hr
  have hi : IntegrableOn (fourth g) (Icc 0 r) := by
    have h1 := hc.mono (show Icc 0 r ⊆ Icc (-r) r from Icc_subset_Icc (by linarith) le_rfl)
    have h2 : ContinuousOn (fun x => distance g 0 (-x)) (Icc 0 r) :=
      hc.comp continuous_neg.continuousOn (fun x hx => ⟨neg_le_neg hx.2,by linarith [hx.1]⟩)
    exact ((h1.pow 4).add (h2.pow 4)).integrableOn_Icc
  let T := (Icc 0 r).indicator (fourth g)
  have ht : Integrable T := hi.integrable_indicator measurableSet_Icc
  have hn (x) : 0 ≤ T x := indicator_nonneg
    (fun y _ => show 0 ≤ fourth g y by unfold fourth; positivity) _
  obtain ⟨h1,h2⟩ := scaled ht (by norm_num : (1/2:ℝ) ≠ 0) (-1)
  simp_rw [show ∀ x : ℝ, -1+x/(1/2) = 2*x-1 by intro x; ring] at h1 h2
  have h3 := (setIntegral_le_integral (s := Icc 0 r) h1 (Eventually.of_forall fun x => hn _)).trans_eq h2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h3
  have h4 : (∫ x, T x) = ∫ x in Icc 0 r, fourth g x := integral_indicator measurableSet_Icc
  rw [h4] at h3
  obtain ⟨h5,h6⟩ := pay_bound p hr hr'
  have h7 := setIntegral_mono_on hi
    (((h1.const_mul (3/2)).integrableOn).add
      (Integrable.const_mul h5 (200000*δ^2))) measurableSet_Icc
    (fun x hx => dyadic p h hg hsub hr' hx)
  simp only [Pi.add_apply] at h7
  rw [integral_add ((h1.const_mul _).integrableOn) (Integrable.const_mul h5 _),
    integral_const_mul,integral_const_mul] at h7
  linarith only [h7,h3,mul_le_mul_of_nonneg_left h6 (sq_nonneg δ)]

theorem integral_both {G : ℝ → ℝ} (hi : IntegrableOn G (Icc (-r) r)) (hr : 0 ≤ r) :
    (∫ t in Icc (-r) r, G t) = ∫ t in Icc 0 r, G t + G (-t) := by
  have h1 := hi.mono_set (show Icc 0 r ⊆ Icc (-r) r by
    exact Icc_subset_Icc (by linarith) le_rfl)
  have h2 := hi.mono_set (show Icc (-r) 0 ⊆ Icc (-r) r from Icc_subset_Icc le_rfl hr)
  have he : (fun x => (Icc (-r) 0).indicator G (-x)) =
      (Icc 0 r).indicator (fun x => G (-x)) := by ext x; simp [indicator,and_comm]
  have h3 := (h2.integrable_indicator measurableSet_Icc).comp_neg
  change Integrable (fun x => (Icc (-r) 0).indicator G (-x)) at h3
  rw [he,integrable_indicator_iff measurableSet_Icc] at h3
  rw [integral_add h1 h3,← integral_indicator (f := fun x => G (-x)) measurableSet_Icc,
    ← he, integral_neg_eq_self, integral_indicator measurableSet_Icc,add_comm]
  have hh := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hr)).mpr h2)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr h1)
  rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hr),intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (neg_le_self hr),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hh
  exact hh.symm

theorem fourth_bound (p : Shape V d δ) (h : ConvexOn ℝ unit V)
    (hg : Curvature I V g) (hsub : Icc (-r) r ⊆ I) (hr : 0 ≤ r) (hr' : r < 1) :
    IntegrableOn (fun t => distance g 0 t ^ 4) (Icc (-r) r) ∧
    (∫ t in Icc (-r) r, distance g 0 t ^ 4) ≤ 4000000 * δ^2 * d := by
  have hi : IntegrableOn (fun t => distance g 0 t ^ 4) (Icc (-r) r) :=
    ((dist_cont hg hsub hr).pow 4).integrableOn_Icc
  exact ⟨hi,(integral_both hi hr).le.trans (fourth_half p h hg hsub hr hr')⟩

end Diagonal.CompactFits

