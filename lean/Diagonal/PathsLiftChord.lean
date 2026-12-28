-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLiftRegular
public import Diagonal.PathsLiftDifferentiation
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

theorem cube_variance (P : Law (Fin n)) : CovBound P ((n:ℝ)+1) := by
  intro v
  have h0 : (∑ j, v j^2) = N v ^ 2 := (N_sq v).symm
  have h1 (x : Transport.Box (Fin n)) : N (coords x) ^ 2 ≤ (n:ℝ)+1 := by
    rw [N_sq]
    have h2 (j : Fin n) : coords x j ^ 2 ≤ 1 := by
      have hh : |coords x j| ≤ 1 := abs_le.mpr (x j).property
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hh
    refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
    simp
  refine (center_le P v 0).trans ?_
  simp only [Pi.zero_apply,sub_zero,h0]
  have hh : Continuous (fun x : Transport.Box (Fin n) => L v (coords x)) :=
    (show Continuous (L v) by unfold L; fun_prop).comp coords_cont
  have hi : Integrable (fun x => L v (coords x)^2) (P : Measure (Transport.Box (Fin n))) :=
    test_integrable P (hh.pow 2)
  refine le_trans (integral_mono hi (integrable_const (((n:ℝ)+1)*N v^2)) ?_) ?_
  · intro x
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_L v (coords x)) 2
    rw [sq_abs,mul_pow] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)).trans_eq (mul_comm _ _))
  simp

variable {i : Fin (n+1)} {a b C R : ℝ}

/-- Build all regularity data for an arbitrary chord in the interior
of the positive marginal. The coarse bound n+1 is used only to build
the auxiliary family on an open neighborhood. -/
theorem sections (hf : IsLaw f) (ho : OnCube f)
    (ha : a ∈ interior {t | 0 < marginal f i t}) (hb : b ∈ interior {t | 0 < marginal f i t})
    (hab : a ≤ b) :
    ∃ S : Sections f i ((n:ℝ)+1), a ∈ S.I ∧ b ∈ S.I := by
  have h := potential_convex hf ho i
  obtain ⟨l,r,hl,hr,hla,hbr⟩ := enlarge isOpen_interior ha hb
  have hsub := h.1.interior.ordConnected.out hl hr
  obtain ⟨g,hg⟩ := curvature_exists h (by linarith : l ≤ r) hsub
  have hx (x : ℝ) : ∃ P, x ∈ Ioo l r → Represents f i x P := by
    by_cases hh : x ∈ Ioo l r
    · have hp : 0 < marginal f i x := interior_subset (hsub (Ioo_subset_Icc_self hh))
      obtain ⟨P,hP⟩ := represents_exists hf ho i hp
      exact ⟨P,fun _ => hP⟩
    exact ⟨⟨Measure.dirac (clip 0),inferInstance⟩,fun h' => (hh h').elim⟩
  choose P hP using hx
  let S : Sections f i ((n:ℝ)+1) :=
    ⟨Ioo l r,isOpen_Ioo,convex_Ioo _ _,P,hP,fun t _ => cube_variance _,g,hg⟩
  exact ⟨S,⟨hla,hab.trans_lt hbr⟩,⟨hla.trans_le hab,hbr⟩⟩

/-- A sharp covariance scale can be supplied for the closed chord
alone, independently of the bound on the larger open interval. -/
theorem chord_bound (hp : Projection41 C) (hC : 0 ≤ C)
    (hf : IsLaw f) (ho : OnCube f) (hR : 1 ≤ R) (S : Sections f i R)
    (ha : a ∈ S.I) (hb : b ∈ S.I) (hab : a ≤ b)
    {Q : ℝ} (hQ : 1 ≤ Q) (hc : ∀ t ∈ Icc a b, CovBound (S.A t) Q) :
    ∃ P : Joint (Fin n), PathEstimate (S.A a) (S.A b) (S.A ((a+b)/2)) P
      (gap (potential f i) a b) (C*Q*pathLength a b S.g ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa only [show (a+a)/2 = a by ring] using point_chord (S.A a) (potential f i) S.g a C Q
  obtain ⟨F⟩ := Match.Potential.exists_potential hf
  obtain ⟨D,hD⟩ := make_refined_lift F ho hR S ha hb hab
  obtain ⟨ν,hν,⟨H⟩⟩ := differentiation hab ha hb D
  let r := fun k => (1+tolerance k)*Q
  have hr (k) : 0 ≤ r k :=
    mul_nonneg (add_nonneg zero_le_one (tol_pos k).le) (by linarith)
  have hr' : Tendsto r atTop (𝓝 Q) := by
    simpa [r] using (tol_limit.const_add 1).mul_const Q
  let U (k) : UniformFamily a b (r k) (D.A k) (D.V k) (D.g k) :=
    { D.family k with cov := hD Q hQ hc k }
  exact conditional_path hab.le hC _ _ _ _ _ D.N
    (fun k => D.A k a) (fun k => D.A k b) (fun k => D.A k ((a+b)/2))
    D.V D.g r (D.sections a ⟨le_rfl,hab.le⟩) (D.sections b ⟨hab.le,le_rfl⟩)
    (D.sections _ ⟨by linarith,by linarith⟩) D.logvol hr' hr ν H
    (fun k => hp _ _ _ hab (hr k) (U k))

end Diagonal.Paths.Lifting
