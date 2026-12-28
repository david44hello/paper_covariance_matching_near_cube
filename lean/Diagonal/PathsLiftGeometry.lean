-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsProjection
public import Diagonal.MatchLift
public import Diagonal.OneDimPrekopa
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths.Lifting
open Affinity Transport
open Match (Potential)
open scoped ENNReal
variable {n k : ℕ} {f : Density (n+1)}

/-! The vertical coordinates are added before taking uniform laws.
On a positive section the radius is 1-W/k. At W = k we keep
the degenerate closed cube and beyond it the fiber is empty. -/

abbrev Space (n k : ℕ) := (Fin n ⊕ Fin k) → ℝ
def left (x : Space n k) : V n := fun i => x (.inl i)
def right (x : Space n k) : V k := fun j => x (.inr j)
def filled (i : Fin (n+1)) (t : ℝ) (x : Space n k) : V (n+1) := i.insertNth t (left x)

theorem cont_left : Continuous (left : Space n k → V n) :=
  continuous_pi fun _ => continuous_apply _
theorem cont_insert (i : Fin (n+1)) (t : ℝ) :
    Continuous (filled i t : Space n k → V (n+1)) := by
  apply continuous_pi
  rw [i.forall_iff_succAbove]
  simp only [filled,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨continuous_const,fun j => continuous_apply _⟩

variable (P : Potential f) (i : Fin (n+1))

def body (k : ℕ) (t : ℝ) : Set (Space n k) :=
  {z | 0 < f (filled i t z) ∧ ∀ j, P.W (filled i t z) + k * |right z j| ≤ k}

def rad (k : ℕ) (t : ℝ) (x : V n) := P.height k (i.insertNth t x)
def density (k : ℕ) (t : ℝ) (x : V n) := (rad P i k t x)^k
def mass (k : ℕ) (t : ℝ) := ∫ x, density P i k t x

theorem W_eq {x : V (n+1)} (hx : 0 < f x) :
    P.W x = -(Real.log P.M + Real.log (f x)) := by
  have e := congrArg Real.log (P.rep x hx)
  rw [Real.log_exp, Real.log_mul P.pos.ne' hx.ne'] at e
  linarith

theorem W_combo {x y : V (n+1)} {a b : ℝ} (hx : 0 < f x) (hy : 0 < f y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    0 < f (a • x + b • y) ∧ P.W (a • x + b • y) ≤ a*P.W x + b*P.W y := by
  have h1 := P.law.concave.1 (x := x) (y := y) hx hy ha hb hab
  have h2 := P.law.concave.2 (x := x) (y := y) hx hy ha hb hab
  simp only [smul_eq_mul] at h2
  refine ⟨h1,?_⟩
  rw [W_eq P h1,W_eq P hx,W_eq P hy]
  linarith only [h2,congrArg (fun t : ℝ => t * Real.log P.M) hab]

theorem interpolate {s t : ℝ} {x y : Space n k}
    (hx : x ∈ body P i k s) (hy : y ∈ body P i k t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • x + b • y ∈ body P i k (a*s+b*t) := by
  have h0 : filled i (a*s+b*t) (a • x + b • y) =
      a • filled i s x + b • filled i t y :=
    OneDim.Projection.combo i s t (left x) (left y) a b
  obtain ⟨hz,hW⟩ := W_combo P hx.1 hy.1 ha hb hab
  simp only [body,mem_ofPred_eq,h0]
  refine ⟨hz,fun j => ?_⟩
  have h1 : |right (a • x + b • y) j| ≤ a*|right x j| + b*|right y j| := by
    change |a*right x j + b*right y j| ≤ _
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
      abs_add_le (a*right x j) (b*right y j)
  linarith only [hW,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (hx.2 j) ha,mul_le_mul_of_nonneg_left (hy.2 j) hb,
    congrArg (fun z : ℝ => z*k) hab]

theorem convex (k : ℕ) (t : ℝ) : Convex ℝ (body P i k t) := by
  intro x hx y hy a b ha hb hab
  simpa only [← add_mul,hab,one_mul] using interpolate P i hx hy ha hb hab

theorem closed (hk : 0 < k) (t : ℝ) : IsClosed (body P i k t) := by
  let F (j : Fin k) (z : Space n k) := Real.exp (k * |right z j| - k) / P.M
  have hF (j) : Continuous (F j) := by unfold F right; fun_prop
  have he : body P i k t = ⋂ j : Fin k, {z | 0 ≤ f (filled i t z) + -F j z} := by
    ext z
    simp only [body,mem_ofPred_eq,mem_iInter,← sub_eq_add_neg,sub_nonneg]
    have h (j) (hz : 0 < f (filled i t z)) :
        F j z ≤ f (filled i t z) ↔ P.W (filled i t z) + k*|right z j| ≤ k := by
      unfold F
      rw [div_le_iff₀ P.pos,mul_comm (f _),← P.rep _ hz,Real.exp_le_exp]
      constructor <;> intro <;> linarith
    constructor
    · exact fun hz j => (h j hz.1).mpr (hz.2 j)
    intro hu
    have hz : 0 < f (filled i t z) :=
      (div_pos (Real.exp_pos _) P.pos).trans_le (hu ⟨0,hk⟩)
    exact ⟨hz,fun j => (h _ hz).mp (hu j)⟩
  rw [he]
  exact isClosed_iInter fun j =>
    ((P.law.upper.comp (cont_insert i t)).add (hF j).neg.upperSemicontinuous).isClosed_preimage 0

theorem inside (ho : OnCube f) (hk : 0 < k) {t : ℝ} {x : Space n k}
    (hx : x ∈ body P i k t) : ∀ j, |x j| ≤ 1 := by
  have hq : filled i t x ∈ Q (n+1) := by
    by_contra hn
    exact hx.1.ne' (ho _ hn)
  rintro (j|j)
  · simpa [filled,left] using hq (i.succAbove j)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<k by exact_mod_cast hk)
  change (k:ℝ)*|right x j| ≤ _
  linarith only [hx.2 j,P.wpos _ hx.1]

theorem compact (ho : OnCube f) (hk : 0 < k) (t : ℝ) : IsCompact (body P i k t) := by
  apply (isCompact_Icc (a := fun _ => (-1:ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
    (closed P i hk t)
  intro x hx
  exact ⟨fun j => (abs_le.mp (inside P i ho hk hx j)).1,
    fun j => (abs_le.mp (inside P i ho hk hx j)).2⟩

theorem rad_nn (k : ℕ) (t : ℝ) (x : V n) : 0 ≤ rad P i k t x := P.height_nonneg k _

theorem rad_le (k : ℕ) (t : ℝ) (x : V n) : rad P i k t x ≤ 1 := by
  unfold rad Match.Potential.height
  split
  next hx => exact max_le zero_le_one (sub_le_self _ (div_nonneg (P.wpos _ hx) (by positivity)))
  exact zero_le_one

theorem density_nn (k : ℕ) (t : ℝ) (x : V n) : 0 ≤ density P i k t x :=
  pow_nonneg (rad_nn _ _ _ _ _) _

theorem density_le (hk : 0 < k) (t : ℝ) (x : V n) :
    density P i k t x ≤ P.M * sectionAt f i t x := P.height_bound hk _

theorem density_off (ho : OnCube f) (hk : 0 < k) (t : ℝ) : OnCube (density P i k t) := by
  intro x hx
  have hq : sectionAt f i t x = 0 := ho _ (fun hu => hx (fun j =>
    by simpa using hu (i.succAbove j)))
  exact le_antisymm ((density_le P i hk t x).trans (by simp [hq])) (density_nn _ _ _ _ _)

end Diagonal.Paths.Lifting

