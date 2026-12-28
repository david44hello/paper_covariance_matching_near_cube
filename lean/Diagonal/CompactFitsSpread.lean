-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsSum
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {P : ℝ} {I : Set ℝ} {A : ℝ → Law (Fin n)} {g : ℝ → ℝ}

/-- An a priori dimension-dependent covariance bound suffices for the
first use of the midpoint part of the section theorem. -/
theorem rough_bound (A : Law (Fin n)) : CovBound A ((n:ℝ)+1) := by
  have h : Directions A (Real.sqrt ((n:ℝ)+1)) := by
    intro v
    rw [Real.sq_sqrt (by positivity)]
    have hc : Continuous (fun y : Points n => L v (coords y)) :=
      (show Continuous (L v) by unfold L; fun_prop).comp coords_cont
    have hi : (∫ y, L v (coords y)^2 ∂(A : Measure (Points n))) ≤
        ∫ _ : Points n, ((n:ℝ)+1) * N v^2 ∂(A : Measure (Points n)) := by
      apply integral_mono (test_integrable A (hc.pow 2)) (integrable_const _)
      intro y
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_L v (coords y)) 2
      rw [sq_abs,mul_pow,N_sq (coords y)] at h1
      have h2 : (∑ i, coords y i ^ 2) ≤ (n:ℝ)+1 := by
        have hh (i) : coords y i ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (y i).property)
        have hh' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
        simpa using hh'.trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (mul_comm _ _))
    simpa [expect] using hi
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)] using h.cov

def sqObs (v : V n) (x : Points n) := L v (coords x)^2

theorem sq_cont (v : V n) : Continuous (sqObs v) :=
  (((show Continuous (L v) by unfold L; fun_prop).comp coords_cont).pow 2)

theorem coupled_second {A B O : Law (Fin n)} {P : Joint (Fin n)} {γ T : ℝ}
    (h : PathEstimate A B O P γ T) (hγ : Real.exp γ ≤ 4) (v : V n) :
    expect A (sqObs v) ≤ 32 * expect O (sqObs v) + 2 * expect B (sqObs v) ∧
    expect B (sqObs v) ≤ 32 * expect O (sqObs v) + 2 * expect A (sqObs v) := by
  let G := sqObs v
  have hc : Continuous G := sq_cont _
  have hm := (h.midpoint G hc (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hγ (integral_nonneg (fun _ => sq_nonneg _)))
  have h1 (z : Points n × Points n) :
      L v (coords (Paths.Transport.mid z)) = (L v (coords z.1) + L v (coords z.2))/2 := by
    simp only [L,coords,Paths.Transport.mid,coordinate,← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := test_integrable P (hc.comp continuous_mid)
  have h3 := test_integrable P (hc.comp continuous_fst)
  have h4 := test_integrable P (hc.comp continuous_snd)
  have aux (U V : Points n × Points n → ℝ) (hu : Continuous U) (hv : Continuous V)
      (h : ∀ z, U z ≤ 8*G (Paths.Transport.mid z)+2*V z) :
      expect P U ≤ 32 * expect O G + 2 * expect P V := by
    have ht := integral_mono (test_integrable P hu)
      ((h2.const_mul 8).add ((test_integrable P hv).const_mul 2)) h
    simp only [Pi.add_apply,Function.comp_apply] at ht
    have hi : Integrable (fun z => 8 * G (Paths.Transport.mid z)) (P : Measure _) := h2.const_mul _
    rw [integral_add hi ((test_integrable P hv).const_mul _),integral_const_mul,integral_const_mul] at ht
    unfold expect at *
    linarith only [ht,hm]
  have he := h.endpoints G hc
  change expect A G ≤ _ ∧ expect B G ≤ _
  rw [← he.1,← he.2]
  constructor
  · refine aux _ _ (hc.comp continuous_fst) (hc.comp continuous_snd) ?_
    intro z
    unfold G sqObs
    rw [h1]
    linarith only [sq_nonneg (L v (coords z.1) + 2*L v (coords z.2))]
  refine aux _ _ (hc.comp continuous_snd) (hc.comp continuous_fst) ?_
  intro z
  unfold G sqObs
  rw [h1]
  linarith only [sq_nonneg (L v (coords z.2) + 2*L v (coords z.1))]

theorem ratio4 {x y : ℝ} (hx : 1/4 ≤ marginal f i x) (hy : 1/4 ≤ marginal f i y)
    (hm : 0 < marginal f i ((x+y)/2)) (hu : marginal f i ((x+y)/2) ≤ 1) :
    Real.exp (gap (potential f i) x y) ≤ 4 := by
  have hx0 : 0 < marginal f i x := by linarith
  have hy0 : 0 < marginal f i y := by linarith
  rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4),gap,potential,potential,potential]
  have h1 := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
    (show 1/2 ≤ 2*marginal f i x by linarith)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
    (show 1/2 ≤ 2*marginal f i y by linarith)
  have h3 := Real.log_le_log (by positivity : 0 < 2*marginal f i ((x+y)/2))
    (show 2*marginal f i ((x+y)/2) ≤ 2 by linarith)
  have h4 : Real.log 4 = Real.log 2 - Real.log (1/2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith only [h1,h2,h3,h4]

theorem rough_compare (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hop : IsOpen I) (hG : Curvature I (potential f i) g)
    (hA : ∀ t ∈ I, Represents f i t (A t))
    (hm : ∀ t ∈ I, 1/4 ≤ marginal f i t ∧ marginal f i t ≤ 1)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (v : V n) :
    expect (A x) (sqObs v) ≤ 32 * expect (A ((x+y)/2)) (sqObs v) + 2 * expect (A y) (sqObs v) := by
  let S : Sections f i ((n:ℝ)+1) := ⟨I,hop,hG.1.1,A,hA,fun _ _ => rough_bound _,g,hG⟩
  have h1 {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :=
    section_path (zero_le_one.trans hc.large) hc.projection hc.approximate hc.differentiate
      hf ho (show 1 ≤ (n:ℝ)+1 by simp) S ha hb hab
  have h2 {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      Real.exp (gap (potential f i) a b) ≤ 4 := by
    have ht := hm _ (hG.1.1.ordConnected.out ha hb
      (show (a+b)/2 ∈ Icc a b from ⟨by linarith,by linarith⟩))
    exact ratio4 (hm _ ha).1 (hm _ hb).1 (by linarith [ht.1]) ht.2
  rcases le_total x y with he|he
  · obtain ⟨P,hP⟩ := h1 hx hy he
    exact (coupled_second hP (h2 hx hy he) v).1
  obtain ⟨P,hP⟩ := h1 hy hx he
  rw [add_comm x y]
  exact (coupled_second hP (h2 hy hx he) v).2


/-- Transfer the global operator estimate to all of the sections using
two good scalar profiles and only the midpoint domination theorem. -/
theorem section_directions (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hop : IsOpen I) (hG : Curvature I (potential f i) g)
    (hA : ∀ t ∈ I, Represents f i t (A t)) (hi : half ⊆ I)
    (hm : ∀ t ∈ I, 1/4 ≤ marginal f i t ∧ marginal f i t ≤ 1)
    (hR : 1 ≤ R) (h : Op f R) {t : ℝ} (ht : t ∈ I) :
    Directions (A t) (256*R) := by
  intro v
  let Y := expect (A t) (fun y => L v (coords y)^2)
  have hr : 0 < R := by linarith
  rcases (nnn v).eq_or_lt with hv|hv
  · have hv0 : v = 0 := by
      ext j
      exact abs_nonpos_iff.mp ((coord_N v j).trans hv.ge)
    simp [hv0,expect,L,N]
  let a := 1/(N v*R)
  have ha : 0 < a := by unfold a; positivity
  let u : V n := fun j => a*v j
  have hn : N (embed i u)*R ≤ 1 := by
    rw [embed_N]
    unfold u
    rw [N_mult,abs_of_pos ha]
    unfold a
    field_simp
    exact le_rfl
  let B := profile f i u (fun x => x^2)
  have he := profile_eval hf ho i u (show Continuous (fun x : ℝ => x^2) by fun_prop)
  have hb (x) : 0 ≤ B x := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (hf.nonneg _)
  obtain ⟨w,hw,h1,h2⟩ := pick_pair he.1 hb (he.2.le.trans (h _ hn)) t
  have hw' := hi (abs_le.mp hw)
  have ho' : (t+w)/2 ∈ I := by
    have h := hG.1.1 ht hw' (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rwa [smul_eq_mul,smul_eq_mul,show 1/2*t+1/2*w = (t+w)/2 by ring] at h
  have aux (x : ℝ) (hx : x ∈ I) (hb : B x ≤ 4) : expect (A x) (sqObs u) ≤ 16 := by
    have he : expect (A x) (sqObs u) = B x / marginal f i x := by
      have hw : Continuous (fun y => L u y ^ 2) := by unfold L; fun_prop
      unfold sqObs
      rw [(hA x hx).2 _ hw]
      simp only [Affinity.cond,ite_eq_right (hA x hx).1.ne',← mul_div_assoc,integral_div,B,profile]
    rw [he,div_le_iff₀ (hA x hx).1]
    linarith only [hb,(hm _ hx).1]
  have h3 : expect (A t) (sqObs u) ≤ 544 := by
    linarith only [rough_compare hc hf ho hop hG hA hm ht hw' u,
      aux _ hw' h1,aux _ ho' h2]
  have h4 : a^2 * Y ≤ 544 := by
    simp only [sqObs,u,L_mult,mul_pow,expect,integral_const_mul] at h3
    exact h3
  unfold a at h4
  field_simp at h4
  change Y ≤ _
  linarith only [h4,sq_nonneg (R*N v)]

end Diagonal.CompactFits

