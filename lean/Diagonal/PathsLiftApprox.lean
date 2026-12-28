-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftCov
public import Diagonal.PathsLiftStieltjes
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

variable {i : Fin (n+1)} {R a b l r l' r' ε : ℝ}
variable (P : Potential f)

theorem V_convex (ho : OnCube f) (i : Fin (n+1)) (hk : 0 < k) :
    ConvexOn ℝ {t | 0 < mass P i k t} (Vlift P i k) := by
  have h := mass_log P i ho hk
  refine ⟨h.1,?_⟩
  intro x hx y hy p q hp hq hpq
  have hh := h.2 hx hy hp hq hpq
  simp only [Vlift,smul_eq_mul] at *
  linarith only [hh,congrArg (fun z : ℝ => z * Real.log (P.M / 2)) hpq]

theorem V_formula (ho : OnCube f) (i : Fin (n+1)) (hk : 0 < k)
    {t : ℝ} (ht : 0 < mass P i k t) :
    Vlift P i k t = Real.log (P.M/2) + Real.log ((2:ℝ)^k) - Real.log (volume.real (body P i k t)) := by
  rw [Vlift,volume_eq P i ho hk,Real.log_mul (by positivity) ht.ne']
  ring

/-- One approximating family, with power index chosen large enough
on an interval strictly larger than the one on which it will be used. -/
theorem make_family (ho : OnCube f) (hR : 1 ≤ R) (S : Sections f i R)
    (hab : a < b) (ha : l < a) (hb : b < r) (hl : l' < l) (hr : r < r')
    (hsub : Icc l' r' ⊆ S.I) (hk : 0 < k) (he : 0 < ε)
    (h : ∀ t ∈ Icc l' r', 0 < mass P i k t ∧
      P.M*marginal f i t ≤ (1+ε)*mass P i k t) :
    ∃ (A : ℝ → Law (Fin n ⊕ Fin k)) (g : ℝ → ℝ)
      (D : UniformFamily a b ((1+ε)*R) A (Vlift P i k) g),
      D.I = Ioo l r ∧ ∀ t ∈ Ioo l r, UniformOn (body P i k t) (A t) := by
  have hI : Ioo l r ⊆ Icc l' r' := fun _ ht => ⟨hl.le.trans ht.1.le,ht.2.le.trans hr.le⟩
  have h0 : Icc l r ⊆ interior {t | 0 < mass P i k t} := by
    refine (Icc_subset_Ioo hl hr).trans (interior_maximal ?_ isOpen_Ioo)
    exact fun t ht => (h t (Ioo_subset_Icc_self ht)).1
  obtain ⟨g,hg⟩ := curvature_exists (V_convex P ho i hk) (by linarith : l ≤ r) h0
  have h1 (t : ℝ) : ∃ A, t ∈ Ioo l r → UniformOn (body P i k t) A := by
    by_cases ht : t ∈ Ioo l r
    · obtain ⟨A,hA⟩ := body_law P i ho hk (h _ (hI ht)).1
      exact ⟨A,fun _ => hA⟩
    exact ⟨⟨Measure.dirac (clip 0),inferInstance⟩,fun h => (ht h).elim⟩
  choose A hA using h1
  have h2 : Icc a b ⊆ Ioo l r := Icc_subset_Ioo ha hb
  have hc (t) (ht : t ∈ Icc a b) : CovBound (A t) ((1+ε)*R) := by
    have ht' := hI (h2 ht)
    exact body_cov P i ho hk (hA _ (h2 ht)) (h _ ht').1 (h _ ht').2 he
      (S.laws _ (hsub ht')) hR (S.cov _ (hsub ht'))
  let D : UniformFamily a b ((1+ε)*R) A (Vlift P i k) g :=
    { I := Ioo l r
      op := isOpen_Ioo
      interval := convex_Ioo _ _
      sub := h2
      K := body P i k
      compact := fun t _ => compact P i ho hk t
      inside := fun _ _ _ hx => inside P i ho hk hx
      full := fun t ht => full P i ho hk (h _ (hI ht)).1
      interpolate := fun _ _ _ _ _ hx _ hy _ _ hp hq hpq =>
        interpolate P i hx hy hp hq hpq
      uniform := hA
      potential := ⟨_,fun t ht => V_formula P ho i hk (h _ (hI ht)).1⟩
      curvature := hg
      cov := hc }
  exact ⟨A,g,D,rfl,hA⟩

def tolerance (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

theorem tol_pos (j) : 0 < tolerance j := by unfold tolerance; positivity

theorem tol_limit : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

include P in
theorem make_refined_lift (ho : OnCube f) (hR : 1 ≤ R) (S : Sections f i R)
    (ha : a ∈ S.I) (hb : b ∈ S.I) (hab : a < b) :
    ∃ L : Lift S a b, ∀ Q : ℝ, 1 ≤ Q → (∀ t ∈ Icc a b, CovBound (S.A t) Q) →
      ∀ k, ∀ t ∈ Icc a b, CovBound (L.A k t) ((1+tolerance k)*Q) := by
  obtain ⟨l,r,hl,hr,hla,hbr⟩ := enlarge S.op ha hb
  obtain ⟨l',r',hl',hr',hll,hrr⟩ := enlarge S.op hl hr
  have hsub := S.interval.ordConnected.out hl' hr'
  have h1 (j : ℕ) : ∃ N : ℕ, j ≤ N ∧ ∀ t ∈ Icc l' r', 0 < mass P i (N+1) t ∧
      P.M*marginal f i t ≤ (1+tolerance j)*mass P i (N+1) t := by
    have h := eventually_mass P ho S hl' hr' (tol_pos j)
    exact ((eventually_ge_atTop j).and ((tendsto_add_atTop_nat 1).eventually h)).exists
  choose N hN hn using h1
  have htop : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have htop' : Tendsto (fun j => N j+1) atTop atTop := (tendsto_add_atTop_nat 1).comp htop
  have h2 (j) := make_family P ho hR S hab hla hbr hll hrr hsub (Nat.succ_pos _)
    (tol_pos j) (hn j)
  choose A g D hI hA using h2
  have h3 (t) (ht : t ∈ S.I) := (V_limit P i ho (S.laws t ht).1).comp htop'
  have h4 : Icc a b ⊆ Ioo l r := Icc_subset_Ioo hla hbr
  have h5 : Ioo l r ⊆ S.I := Ioo_subset_Icc_self.trans (S.interval.ordConnected.out hl hr)
  have h6 : Tendsto (fun j => (1+tolerance j)*R) atTop (𝓝 R) := by
    simpa using (tol_limit.const_add 1).mul_const R
  have h7 (t) (ht : t ∈ Icc a b) : TestLimit
      (fun j => horizontalLaw (A j t)) (S.A t) :=
    horizontal_limit P i ho (S.laws t (h5 (h4 ht))) htop (fun j => hA j t (h4 ht))
  let L : Lift S a b :=
    ⟨N,htop,A,(fun j => Vlift P i (N j+1)),g,(fun j => (1+tolerance j)*R),
      fun j => mul_nonneg (add_nonneg zero_le_one (tol_pos j).le) (by linarith),D,
      h7,fun t ht => h3 _ (h5 (h4 ht)),
      ⟨Ioo l r,isOpen_Ioo,h4,h5,fun j => (hI j).symm.subset,fun _ ht => h3 _ (h5 ht)⟩,h6⟩
  refine ⟨L,?_⟩
  intro Q hQ hcov j t ht
  have ht' : t ∈ Icc l' r' := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact body_cov P i ho (Nat.succ_pos (N j)) (hA j t (h4 ht))
    (hn j t ht').1 (hn j t ht').2 (tol_pos j) (S.laws _ (hsub ht')) hQ (hcov t ht)

include P in
theorem make_lift (ho : OnCube f) (hR : 1 ≤ R) (S : Sections f i R)
    (ha : a ∈ S.I) (hb : b ∈ S.I) (hab : a < b) :
    Nonempty (Lift S a b) := by
  obtain ⟨D,_⟩ := make_refined_lift P ho hR S ha hb hab
  exact ⟨D⟩

end Diagonal.Paths.Lifting

namespace Diagonal.Paths

/-- The power lifts give the full approximation required by section_path. -/
theorem approximation : Approximation := by
  intro m f i R hf ho hR S a ha b hb hab
  obtain ⟨P⟩ := Match.Potential.exists_potential hf
  exact Lifting.make_lift P ho hR S ha hb hab

end Diagonal.Paths
