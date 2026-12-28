-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsControl
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

variable {f : Density (n+1)} {B A R C κ ρ H : ℝ} {h : ℝ → ℝ}

/-- Data about the original density. The probability kernels are
specified by normalized section integrals, without any regularity
required in the indexing variable. -/
structure Source (f : Density (n+1)) (A B H : ℝ) (h : ℝ → ℝ) where
  R : ℝ
  large : 1 ≤ R
  size : (256*R)^2 ≤ H * (1+Real.sqrt (rows (fun i j => cov f i j)))
  op : Op f R
  P : Fin (n+1) → ℝ → Law (Fin n)
  laws : ∀ i, ∀ t ∈ core (A*zi B f i), Represents f i t (P i t)
  g : Fin (n+1) → ℝ → ℝ
  curvature : ∀ i, Curvature (core (A*zi B f i)) (potential f i) (g i)
  convex : ∀ i, ConvexOn ℝ (wide (A * zi B f i)) (potential f i)
  flat : ∀ i, ∀ t : ℝ, |t| ≤ 1/2 → ∀ j : Fin n, ∀ W : ℝ → ℝ, Continuous W →
    ∀ K : ℝ, 0 ≤ K → (∀ x, |x| ≤ 1 → |W x| ≤ K) →
      |expect (P i t) (fun y => W (coordinate j y)) - ∫ x, W x * line x| ≤ K/(64*H^2)
  poincare : ∀ i, Concentration f i (256*R) H h

theorem Op.linear (h : Op f R) (hr : 1 ≤ R) (hH : 128 ≤ H) (i : Fin (n+1)) :
    Concentration f i (256*R) H id := by
  intro u hu
  refine ⟨0,?_⟩
  have h0 : 0 < R := by linarith
  let v := fun j => (1/R)*u j
  have hv : N (embed i v)*R ≤ 1 := by
    rw [embed_N]
    unfold v
    rw [N_mult,abs_of_pos (by positivity : 0 < 1/R)]
    field_simp
    exact hu
  have he (x : V (n+1)) : L (embed i v) x = (1/R)*project id u (i.removeNth x) := by
    have hx := embed_L i v (x i) (i.removeNth x)
    rw [Fin.insertNth_self_removeNth] at hx
    rw [hx]
    exact L_mult _ _ _
  have h1 := h _ hv
  simp only [avg,he,mul_pow,mul_assoc,integral_const_mul] at h1
  simp only [sub_zero]
  have h2 : (∫ x, project id u (i.removeNth x)^2*f x) ≤ R^2 := by
    field_simp at h1
    exact h1
  exact h2.trans (pow_le_pow_left₀ h0.le (by nlinarith) _)

theorem Source.background (D : Source f A B H h) (hp : Prekopa)
    (hf : IsLaw f) (ho : OnCube f) (hH : 128 ≤ H)
    (hE : ∀ i, Nonempty (Expansion (marginal f i) A (zi B f i)))
    (hd : ∀ i, A*zi B f i ≤ 1/1024) : Nonempty (Background f A B H h) := by
  have hs : 1 ≤ 256*D.R := by linarith [D.large]
  have h1 (i) (t) (ht : t ∈ core (A*zi B f i)) : Directions (D.P i t) (256*D.R) :=
    section_control hp hf ho (hE i).some (hd i) D.large D.op ht (D.laws _ _ ht)
  let S (i) : Sections f i ((256*D.R)^2) :=
    ⟨core (A*zi B f i), isOpen_lt continuous_abs continuous_const,
      (D.curvature i).1.1,D.P i,D.laws i,fun _ ht => (h1 i _ ht).cov,D.g i,D.curvature i⟩
  refine ⟨⟨256*D.R,hs,D.size,S,fun _ => rfl,D.convex,?_,D.flat,
    fun i => D.op.linear D.large hH i,D.poincare⟩⟩
  intro i t ht
  exact (h1 i t (show |t| < 1-64*(A*zi B f i) by linarith [hd i])).centroid
    (h1 i 0 (show |(0:ℝ)| < 1-64*(A*zi B f i) by rw [abs_zero]; linarith [hd i]))
    (by linarith)

def SourceInputs (B ρ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (H δ : ℝ) (h : ℝ → ℝ), 1024*A ≤ H ∧ 0 < δ ∧ SmoothTest h H ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ δ →
      (∀ i, Nonempty (Expansion (marginal f i) A (zi B f i))) →
      (∀ i, A*zi B f i ≤ 1/1024) → Nonempty (Source f A B H h)

theorem background_inputs (hp : Prekopa) (h : SourceInputs B ρ) : BackgroundInputs B ρ := by
  intro A hA
  obtain ⟨H,d,u,ha,hd,hu,hh⟩ := h A hA
  refine ⟨H,d,u,ha,hd,hu,?_⟩
  intro m f hf ho hρ hz hE hδ
  obtain ⟨D⟩ := hh f hf ho hρ hz hE hδ
  exact D.background hp hf ho hu.size hE hδ

end Diagonal.Paths
