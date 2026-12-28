-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsLocal
public import Diagonal.CompactTests
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests.FromPaths
open Diagonal.Paths Affinity
variable {n : ℕ} {f : Density (n+1)} {A B C H κ ρ : ℝ} {h : ℝ → ℝ}

/-- The preceding §4 background data for a prescribed test in all dimensions. -/
def AlignedBackground (B ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ H δ : ℝ, 1024*A ≤ H ∧ 0 < δ ∧ SmoothTest h H ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      (∀ i, Nonempty (Expansion (marginal f i) A (zi B f i))) →
      (∀ i, A*zi B f i ≤ 1/1024) → Nonempty (Background f A B H h)

/-- Refinement of PathsLocal.Background.data retaining the equality of
the chosen test. Its original Nonempty conclusion forgets this field. -/
theorem data_with_test (D : Background f A B H h) (hc : PathInputs C)
    (hf : IsLaw f) (ho : OnCube f) (ht : SmoothTest h H) (ha : 1024*A ≤ H)
    (hz : 0 ≤ z B f) (hd : ∀ i, 0 ≤ A*zi B f i ∧ A*zi B f i ≤ 1/512)
    (hE : ∀ i, Nonempty (Expansion (marginal f i) A (zi B f i)))
    (he : ∀ i, (C+H)*(32*Real.sqrt (A*zi B f i)) ≤ 1/8) :
    ∃ d : Data f B H, d.h = h := by
  let e := fun i => 32*Real.sqrt (A*zi B f i)
  have hD (i) : ∃ r : Row f i D.s (e i), r.S = D.S i :=
    core_row (hE i).some (hd i).2 (D.S i) (D.interval i) (D.convex i)
  choose R hR using hD
  have heq : Diagonal.Paths.energy e ≤ H*z B f := by
    have h1 (i) : e i ^ 2 = 1024*A*zi B f i := by
      unfold e
      rw [mul_pow,Real.sq_sqrt (hd i).1]
      ring
    simp only [Diagonal.Paths.energy,h1,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right ha hz
  have hH := ht.size
  have hH0 : 0 < H := by linarith
  have hC := hc.large
  have h1 (i) : C*e i ≤ 1/2 ∧ H*e i ≤ 1/8 := by
    have h2 : (C+H)*e i ≤ 1/8 := he i
    have h3 := (R i).e_nn
    constructor <;> linarith only [h2,mul_nonneg hH0.le h3,
      mul_nonneg (show 0 ≤ C by linarith) h3]
  have hm (i) : ∀ t, |t| ≤ 1/2 → N ((R i).M t - (R i).M 0) ≤ 2*D.s := by
    unfold Row.M
    rw [hR]
    exact D.centroid i
  have hpath (i) := hc.chords hf ho D.large (R i)
  have hclose (i) : (R i).Close H := by
    unfold Row.Close Row.value
    rw [hR]
    exact D.flat i
  refine ⟨⟨D.s,D.large,D.size,e,heq,R,h,?_⟩,rfl⟩
  refine ⟨by linarith,ht.cont,ht.lip,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => diff_bound hf ho i continuous_id hH0 (fun _ h => h.trans (by linarith))
  · exact fun i => diff_bound hf ho i ht.cont hH0 (fun _ _ => ht.bound _)
  · exact fun i => (R i).good_mass hf ho ((congrArg Sections.I (hR i)).trans (D.interval i)) (hd i).1 rfl
  · exact fun i => (R i).second_bound hf ho D.large hH hC (hpath i)
      (h1 i).1 (hm i) continuous_id (fun x y =>
        le_mul_of_one_le_left (abs_nonneg _) (by linarith)) (D.linear i)
  · exact fun i => (R i).second_bound hf ho D.large hH hC (hpath i)
      (h1 i).1 (hm i) ht.cont ht.small_lip (D.poincare i)
  · exact fun i => (R i).multiplier_lower hf ho ht.toCompactTest (h1 i).2
  exact fun i => (R i).close_shift (hclose i) ht.toCompactTest

theorem from_background (hc : PathInputs C) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hback : AlignedBackground B ρ h) : WithTest B ρ h := by
  obtain ⟨A,d,hA,hd,hE⟩ := hm
  obtain ⟨H,δ,ha,hδ,ht,hh⟩ := hback A hA
  have hH : 1 ≤ H := by linarith [ht.size]
  have hC := hc.large
  have hp : 0 < 256*(C+H) := by linarith
  let r := 1/(256*(C+H))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨H,min (min d δ) (min (1/1024) (r^2)/A),hH,by positivity,?_⟩
  intro m f hf ho hρ hz
  have hu (i) : A*zi B f i ≤ min (1/1024) (r^2) :=
    (le_div_iff₀' hA).mp ((zi_bounds hs hk hb hf ho i).2.trans (hz.trans (min_le_right _ _)))
  obtain ⟨D⟩ := hh f hf ho hρ (hz.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (fun i => hE f hf ho i ((zi_bounds hs hk hb hf ho i).2.trans
      (hz.trans ((min_le_left _ _).trans (min_le_left _ _)))))
    (fun i => (hu i).trans (min_le_left _ _))
  refine data_with_test D hc hf ho ht ha (z_nonneg hs hk hb hf ho)
    (fun i => ⟨mul_nonneg hA.le (zi_bounds hs hk hb hf ho i).1,(hu i).trans ((min_le_left _ _).trans (by norm_num))⟩)
    (fun i => hE f hf ho i ((zi_bounds hs hk hb hf ho i).2.trans
      (hz.trans ((min_le_left _ _).trans (min_le_left _ _))))) ?_
  intro i
  have h1 : Real.sqrt (A*zi B f i) ≤ r :=
    Real.sqrt_le_iff.mpr ⟨hr.le,(hu i).trans (min_le_right _ _)⟩
  unfold r at h1
  linarith only [(le_div_iff₀ hp).mp h1]


theorem background_shared (hb : 4 ≤ B) (hc : PathInputs C)
    (ht : AlignedBackground B (1/2) fixed) (hp : BoxFlatness B (1/2)) :
    RectangleInputs B fixed ∧
      ∃ K : ℝ, 1 ≤ K ∧ Linear.Scalar K ∧ Linear.Tests K fixed ∧
        ∀ c : ℝ, 192 + 72*K + 36*(1+size)*K ≤ c → Match.TestBound c :=
  fixed_shared hb hc (from_background hc OneDim.scalar one_pos hb (OneDim.marginalExpansion hb) ht) hp


/-- The normalized test constructed here meets the §4 smooth-test
conditions for every sufficiently large coefficient. -/
theorem smooth_test (t : CompactTests.Test h H) :
    ∃ K : ℝ, ∀ R : ℝ, K ≤ R → SmoothTest h R := by
  have hc := t.smooth.continuous_deriv (by simp)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hl : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨by norm_num,by norm_num⟩)
  have hd (x : ℝ) : ‖deriv h x‖ ≤ L := by
    by_cases hx : |x| ≤ 1
    · exact hL x (abs_le.mp hx)
    have he : h =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1:ℝ)) continuous_const continuous_abs).mem_nhds (show 1 < |x| from not_le.mp hx)]
        with y hy
      exact t.support y (by change 1 < |y| at hy; linarith)
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact hl
  have lip (x y : ℝ) : |h x - h y| ≤ L * |x-y| := by
    have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := h) (fun z _ => (t.smooth.differentiable (by simp)) z)
      (fun z _ => hd z) (mem_univ x) (mem_univ y)
    simpa only [Real.norm_eq_abs,abs_sub_comm] using he
  refine ⟨128*(1+H+L),?_⟩
  intro R hR
  have hH := t.pos
  have hL' : L ≤ R/128 := by linarith
  refine ⟨⟨by linarith,t.cont,fun x y =>
    (lip x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),
    ?_,fun x hx => t.support x (by linarith),t.zero,t.normalized⟩,by linarith,?_⟩
  · intro x
    by_cases hx : |x| ≤ 1
    · exact (t.bdd _ hx).trans (by linarith)
    rw [t.support x (by linarith),abs_zero]
    linarith
  exact fun x y => (lip x y).trans (mul_le_mul_of_nonneg_right hL' (abs_nonneg _))

end Diagonal.CompactTests.FromPaths

