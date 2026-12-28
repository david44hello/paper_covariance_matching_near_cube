-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsSpread
public import Diagonal.CompactFitsPoincare
public import Diagonal.PathsOp
public import Diagonal.PathsLiftLaw
public import Diagonal.PathsLiftStieltjes
public import Diagonal.PathsLiftDifferentiation
public import Diagonal.PathsLift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}


variable {Q r t s : ℝ}

theorem cond_op {P : Law (Fin n)} (ha : Represents f i t P) (hs : Directions P 512) :
    Op (Affinity.cond f i t) 512 := by
  intro v hv
  have h1 := hs v
  rw [ha.2 (fun y => L v y ^ 2) (by unfold L; fun_prop)] at h1
  apply h1.trans
  have h2 := pow_le_pow_left₀ (mul_nonneg (nnn v) (show (0:ℝ) ≤ 512 by norm_num)) hv 2
  linarith only [h2]

/-- On every compact subinterval use an open neighborhood. This allows
the full distributional curvature to have infinite mass near the two
boundary points of the original interval. -/
theorem make_family (hc₀ : PathInputs C) (hp' : Poincare Q) (hq : 0 < Q)
    (hf : IsLaw f) (ho : OnCube f)
    (hm : ∀ x ∈ unit, 1/4 ≤ marginal f i x ∧ marginal f i x ≤ 1)
    (h : Op f 2) (hr : 1/2 ≤ r) (hr' : r < 1)
    (hh : ContDiff ℝ 1 CompactTests.fixed) (hK : 1 ≤ K)
    (hl : ∀ x y, |CompactTests.fixed x - CompactTests.fixed y| ≤ K * |x-y|) :
    Nonempty (Family f i r (512^2) (5*(Q*512^2*K^2)^2) CompactTests.fixed) := by
  have ht (t : ℝ) (ht : t ∈ unit) : 0 < marginal f i t := by linarith [(hm t ht).1]
  let a := (r+1)/2
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have hr0 : r < a := by unfold a; linarith
  have hsub : Icc (-a) a ⊆ unit := Icc_subset_Ioo (by linarith) ha'
  have hsub' : Icc (-r) r ⊆ Ioo (-a) a := Icc_subset_Ioo (by linarith) hr0
  have hsub'' := Ioo_subset_Icc_self.trans hsub
  have hc := convex_potential hf ho ht
  obtain ⟨g,hg⟩ := Lifting.curvature_exists hc (neg_le_self ha.le)
    (by rw [isOpen_Ioo.interior_eq]; exact hsub)
  have he (t : ℝ) : ∃ P, t ∈ unit → Represents f i t P := by
    by_cases hu : t ∈ unit
    · obtain ⟨P,hP⟩ := Lifting.represents_exists hf ho i (ht _ hu)
      exact ⟨P,fun _ => hP⟩
    obtain ⟨P,_⟩ := Lifting.represents_exists hf ho i (ht 0 ⟨by norm_num,by norm_num⟩)
    exact ⟨P,fun h' => (hu h').elim⟩
  choose P hv using he
  have hw (x : ℝ) (hx : x ∈ Ioo (-a) a) : Directions (P x) 512 := by
    have hh : half ⊆ Ioo (-a) a := (Icc_subset_Icc (neg_le_neg hr) hr).trans hsub'
    have he := section_directions hc₀ hf ho isOpen_Ioo hg
      (A := P) (fun t hu => hv t (hsub'' hu)) hh (fun t hu => hm t (hsub'' hu))
      (by norm_num : (1:ℝ) ≤ 2) h hx
    norm_num at he
    exact he
  let S : Sections f i (512^2) := ⟨Ioo (-a) a,isOpen_Ioo,convex_Ioo _ _,P,
    (fun x hx => hv x (hsub'' hx)),(fun x hx => (hw x hx).cov),g,hg⟩
  have hs (x : ℝ) (hx : x ∈ Icc (-r) r) (U : ℝ → ℝ) (hU : ContDiff ℝ 1 U)
      (hL : ∀ a b, |U a - U b| ≤ K*|a-b|) :
      Moment4 (S.A x) U (5*(Q*512^2*K^2)^2) := by
    have hhx := hsub'' (hsub' hx)
    exact fourth_section hp' hq hf ho (hv _ hhx) (by norm_num)
      (cond_op (hv _ hhx) (hw _ (hsub' hx))) hU (zero_le_one.trans hK) hL
  exact ⟨⟨S,hsub',fun x hx => hs x hx id contDiff_id
    (fun a b => le_mul_of_one_le_left (abs_nonneg _) hK),fun x hx => hs x hx _ hh hl⟩⟩

end Diagonal.CompactFits

