-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsVariance
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

/-- Uniform scalar test, normalized as in §4. -/
structure SmoothTest (h : ℝ → ℝ) (H : ℝ) : Prop extends CompactTest h H where
  size : 128 ≤ H
  small_lip : ∀ x y, |h x - h y| ≤ H/128*|x-y|

variable {f : Density (n+1)} {s e H C ρ B A κ : ℝ} {h : ℝ → ℝ}

/-- The data before using §3. In particular there is no hypothesis
on the size of the chords, regression residuals or covariance rows. -/
structure Background (f : Density (n+1)) (A B H : ℝ) (h : ℝ → ℝ) where
  s : ℝ
  large : 1 ≤ s
  size : s^2 ≤ H * (1+Real.sqrt (rows (fun i j => cov f i j)))
  S : ∀ i, Sections f i (s^2)
  interval : ∀ i, (S i).I = core (A * zi B f i)
  convex : ∀ i, ConvexOn ℝ (wide (A * zi B f i)) (potential f i)
  centroid : ∀ i, ∀ t : ℝ, |t| ≤ 1/2 →
    N (bary ((S i).A t) - bary ((S i).A 0)) ≤ 2*s
  flat : ∀ i, ∀ t : ℝ, |t| ≤ 1/2 → ∀ j : Fin n, ∀ W : ℝ → ℝ, Continuous W →
    ∀ K : ℝ, 0 ≤ K → (∀ x, |x| ≤ 1 → |W x| ≤ K) →
      |expect ((S i).A t) (fun y => W (coordinate j y)) - ∫ x, W x * line x| ≤ K/(64*H^2)
  linear : ∀ i, Concentration f i s H id
  poincare : ∀ i, Concentration f i s H h

def BackgroundInputs (B ρ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (H δ : ℝ) (h : ℝ → ℝ), 1024*A ≤ H ∧ 0 < δ ∧ SmoothTest h H ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      (∀ i, Nonempty (Expansion (marginal f i) A (zi B f i))) →
      (∀ i, A*zi B f i ≤ 1/1024) → Nonempty (Background f A B H h)

theorem diff_bound (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1))
    (hc : Continuous h) (hH : 0 < H) (h1 : ∀ t, |t| ≤ 1 → |h t| ≤ H/2) :
    BoundedDiff f i h H := by
  intro t ht
  refine (abs_sub _ _).trans ?_
  have hh : |Affinity.average f h i| ≤ H/2 := by
    unfold Affinity.average
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (test_int hf ho (show BoundedTest h (H/2) from ⟨hc,by positivity,h1⟩) i).norm
      (hf.integrable.const_mul (H/2)) ?_).trans ?_)
    · intro x
      by_cases hx : x ∈ Q (n+1)
      · simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg x)]
        exact mul_le_mul_of_nonneg_right (h1 _ (hx i)) (hf.nonneg _)
      simp [ho x hx]
    rw [integral_const_mul,hf.mass,mul_one]
  linarith only [h1 _ ht,hh]

theorem Background.data (D : Background f A B H h) (hc : PathInputs C)
    (hf : IsLaw f) (ho : OnCube f) (ht : SmoothTest h H) (ha : 1024*A ≤ H)
    (hz : 0 ≤ z B f) (hd : ∀ i, 0 ≤ A*zi B f i ∧ A*zi B f i ≤ 1/512)
    (hE : ∀ i, Nonempty (Expansion (marginal f i) A (zi B f i)))
    (he : ∀ i, (C+H)*(32*Real.sqrt (A*zi B f i)) ≤ 1/8) :
    Nonempty (Data f B H) := by
  let e := fun i => 32*Real.sqrt (A*zi B f i)
  have hD (i) : ∃ r : Row f i D.s (e i), r.S = D.S i :=
    core_row (hE i).some (hd i).2 (D.S i) (D.interval i) (D.convex i)
  choose R hR using hD
  have heq : energy e ≤ H*z B f := by
    have h1 (i) : e i ^ 2 = 1024*A*zi B f i := by
      unfold e
      rw [mul_pow,Real.sq_sqrt (hd i).1]
      ring
    simp only [energy,h1,← Finset.mul_sum]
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
  refine ⟨⟨D.s,D.large,D.size,e,heq,R,h,?_⟩⟩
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

theorem local_inputs (hc : PathInputs C) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (h : BackgroundInputs B ρ) : LocalInputs B ρ := by
  obtain ⟨A,d,hA,hd,hE⟩ := hm
  obtain ⟨H,δ,u,ha,hδ,ht,hh⟩ := h A hA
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
  refine D.data hc hf ho ht ha (z_nonneg hs hk hb hf ho)
    (fun i => ⟨mul_nonneg hA.le (zi_bounds hs hk hb hf ho i).1,(hu i).trans ((min_le_left _ _).trans (by norm_num))⟩)
    (fun i => hE f hf ho i ((zi_bounds hs hk hb hf ho i).2.trans
      (hz.trans ((min_le_left _ _).trans (min_le_left _ _))))) ?_
  intro i
  have h1 : Real.sqrt (A*zi B f i) ≤ r :=
    Real.sqrt_le_iff.mpr ⟨hr.le,(hu i).trans (min_le_right _ _)⟩
  unfold r at h1
  linarith only [(le_div_iff₀ hp).mp h1]

end Diagonal.Paths
