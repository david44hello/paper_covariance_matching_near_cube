-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.FlatLimitTransfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.FlatLimit
open Affinity OneDim OneDim.Projection Parallel Parallel.Direct

/-! §2, Lemma 2.2. Apply fixed-dimensional flatness at k = 1,2,3.
In a section, repeated test indices use the pair estimate and distinct
indices use the triple estimate. No normalization of a zero section
is necessary. -/

variable {n k m : ℕ} {f : Density n} {B ρ R e : ℝ}

/-- The simultaneous pointwise conclusion on the one-, two- and
three-coordinate marginals, in any order of successive insertion. -/
def Projections (f : Density n) (R e : ℝ) : Prop :=
  ∀ {k m : ℕ}, 1 ≤ k → k ≤ 3 → ∀ S : Select n k m, Estimate (S.profile f) R e

theorem projections (hB : 4 ≤ B) (hr : 0 < ρ) (hr' : ρ < 1)
    (hR : 0 ≤ R) (hR' : R < 1) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (f : Density n), IsLaw f → OnCube f → Pair f ρ →
      z B f ≤ δ → Projections f R e := by
  obtain ⟨d₁,h₁,p₁⟩ := fixed 1 hB hr hr' hR hR' he
  obtain ⟨d₂,h₂,p₂⟩ := fixed 2 hB hr hr' hR hR' he
  obtain ⟨d₃,h₃,p₃⟩ := fixed 3 hB hr hr' hR hR' he
  refine ⟨min d₁ (min d₂ d₃),by positivity,?_⟩
  intro n f hf ho hp hz k m hk hk' S
  have hl := S.law hf ho
  have hc := S.off ho
  have hpair := S.pair hf hp
  have hh := (S.z_le hB hf ho).trans hz
  interval_cases k
  · exact p₁ _ hl hc hpair (hh.trans (min_le_left _ _))
  · exact p₂ _ hl hc hpair (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact p₃ _ hl hc hpair (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))

lemma Projections.off {f : Density (n+1)} (h : Projections f R e) (hf : IsLaw f) :
    Off f e := by
  intro i j hij
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  cases n with
  | zero => exact Fin.elim0 l
  | succ n =>
    let S := Select.cons i (Select.cons l (Select.nil n))
    have hc := (h (by decide) (by decide) S).off 0 1 (by decide)
    rw [S.cov_eq hf] at hc
    exact hc

lemma Projections.marginal {f : Density (n+1)} (h : Projections f R e) (i : Fin (n+1))
    (t : ℝ) : 2*Affinity.marginal f i t ≤ 1+e := by
  have hh := (h (by decide) (by decide) (Select.cons i (Select.nil n))).upper (fun _ => t)
  change Affinity.marginal f i t ≤ (1+e)*ht 1 at hh
  rw [ht,cubeVolume,pow_one] at hh
  linarith

lemma Projections.section {f : Density (n+1)} (h : Projections f R e) (ho : OnCube f)
    (i : Fin (n+1)) (t : ℝ) (S : Select n k m) (hk : k ≤ 2) (x : V k) :
    S.profile (sectionAt f i t) x ≤ (1+e)/2 * cube k x := by
  by_cases hx : x ∈ Q k
  · have hh := (h (by omega) (by omega) (S.cons i)).upper (Fin.cons t x)
    have he : (S.cons i).profile f (Fin.cons t x) = S.profile (sectionAt f i t) x := by
      have hx' : Fin.tail (Fin.cons t x : V (k+1)) = x := by ext; simp [Fin.tail]
      simp only [Select.profile,Select.cons,Fin.cons_zero,hx',sectionAt]
    rw [he,ht,cubeVolume,pow_succ] at hh
    rw [cube,uniform,indicator_of_mem hx,cubeVolume]
    simpa only [mul_inv_rev,div_eq_mul_inv,mul_assoc] using hh
  have hs : OnCube (sectionAt f i t) := by
    intro y hy
    exact ho _ (fun h => hy (fun j => by simpa only [Fin.insertNth_apply_succAbove]
      using (h (i.succAbove j))))
  rw [S.off hs x hx,cube_off_Q _ hx,mul_zero]

lemma Projections.dom {f : Density (n+1)} (h : Projections f R e) (hf : IsLaw f)
    (ho : OnCube f) (i : Fin (n+1)) (t : ℝ) :
    Dom2 (sectionAt f i t) ((1+e)/2) := by
  intro j k W hw hm hb
  have hs := (box_of_law hf ho).slice i t
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    by_cases he : k = j
    · subst k
      let S := Select.cons j (Select.nil n)
      exact S.test hs (h.section ho i t S (by decide)) W
        (fun x y hxy => hw x y (hxy 0) (hxy 0)) hm hb
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
    cases n with
    | zero => exact Fin.elim0 l
    | succ n =>
      let S := Select.cons j (Select.cons l (Select.nil n))
      exact S.test hs (h.section ho i t S (by decide)) W
        (fun x y hxy => hw x y (hxy 0) (hxy 1)) hm hb

/-- The precise flatness input of §6. Both marginal and section bounds
hold pointwise before passing to the a.e. statement. -/
theorem flatProjections (hB : 4 ≤ B) (hr : 0 < ρ) (hr' : ρ < 1) :
    Affinity.FlatProjections B ρ := by
  intro e he
  obtain ⟨δ,hδ,h⟩ := projections hB hr hr' (R := 1/2) (by norm_num) (by norm_num) he
  refine ⟨δ,hδ,?_⟩
  intro n f hf ho hp hz
  have hh : Projections f (1/2) e := h f hf ho hp hz
  exact ⟨hh.off hf,fun i => .of_forall fun t _ => ⟨hh.marginal i t,hh.dom hf ho i t⟩⟩

end Diagonal.FlatLimit
