-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsSection
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport

/-- Global, uncentered second moment bound on linear functionals.
The normalization makes the unit ball depend on R. -/
def Op (f : Density n) (R : ℝ) : Prop :=
  ∀ v : V n, N v * R ≤ 1 → avg f v (fun x => x^2) ≤ 1

variable {f : Density (n+1)} {i : Fin (n+1)} {A q R t : ℝ}

theorem section_control (hp : Prekopa) (hf : IsLaw f) (ho : OnCube f)
    (E : Expansion (marginal f i) A q) (hd : A*q ≤ 1/1024)
    (hR : 1 ≤ R) (h : Op f R) (ht : t ∈ core (A*q)) {P : Law (Fin n)}
    (hP : Represents f i t P) (v : V n) :
    expect P (fun y => L v (coords y) ^ 2) ≤ (256*R)^2 * N v ^ 2 := by
  have hd0 := (abs_nonneg _).trans E.height
  have h0 : 0 < R := by linarith
  have hlow (x : ℝ) (hx : x ∈ core (A*q)) : 1/4 ≤ marginal f i x := by
    have ha : |x| < 1-4*A/(1/2)*q := by
      change |x| < 1-64*(A*q) at hx
      linarith
    have hu := E.core (by norm_num : (0:ℝ)<1/2) (by norm_num) (by linarith) ha
    linarith
  have hc (x : ℝ) (hx : |x| ≤ 1/2) : 1/4 ≤ marginal f i x :=
    hlow x (show |x| < 1-64*(A*q) by linarith)
  have ht' : |t| < 1 := by change |t| < 1-64*(A*q) at ht; linarith
  let Y := expect P (fun y => L v (coords y) ^ 2)
  have hy : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  rcases (nnn v).eq_or_lt with hv | hv
  · have hv0 : v = 0 := by
      ext j
      exact abs_nonpos_iff.mp ((coord_N v j).trans hv.ge)
    simp [hv0,expect,L,N]
  let a := 1/(N v*R)
  have ha : 0 < a := by unfold a; positivity
  let u : V n := fun j => a*v j
  have h1 : N (embed i u)*R ≤ 1 := by
    rw [embed_N]
    unfold u
    rw [N_mult,abs_of_pos ha]
    unfold a
    field_simp
    exact le_rfl
  have hi := section_square hp hf ho
    (fun x hx => (expansion_bounds E (by linarith) hx).2) hc (h _ h1) ht'
  have h2 : expect P (fun y => L u (coords y)^2) = profile f i u (fun x => x^2) t /
      marginal f i t := by
    have hw : Continuous (fun y => L u y ^ 2) := by unfold L; fun_prop
    rw [hP.2 _ hw]
    simp only [Affinity.cond,ite_eq_right hP.1.ne',← mul_div_assoc,integral_div,profile]
  have h3 : expect P (fun y => L u (coords y)^2) ≤ 48000 := by
    rw [h2,div_le_iff₀ hP.1]
    linarith only [hi,hlow t ht]
  have h4 : a^2 * Y ≤ 48000 := by
    simp only [u,L_mult,mul_pow,expect,integral_const_mul] at h3
    exact h3
  unfold a at h4
  field_simp at h4
  change Y ≤ _
  linarith only [h4,sq_nonneg (R*N v)]

def Directions (P : Law (Fin n)) (s : ℝ) : Prop :=
  ∀ v : V n, expect P (fun y => L v (coords y)^2) ≤ s^2 * N v^2

theorem Directions.cov {P : Law (Fin n)} {s : ℝ} (h : Directions P s) : CovBound P (s^2) := by
  intro u
  have hc : Continuous (fun x : Points n => L u (coords x)) :=
    (show Continuous (L u) by unfold L; fun_prop).comp coords_cont
  have he := expect_center_sq P hc
  rw [L_bary] at he
  have hh (x : Points n) : (∑ j, u j * (coordinate j x - bary P j)) =
      L u (coords x) - L u (bary P) := (L_sub u (coords x) (bary P))
  simp only [hh]
  rw [he,← N_sq]
  exact (sub_le_self _ (sq_nonneg _)).trans (h u)

theorem Directions.mean {P : Law (Fin n)} {s : ℝ} (h : Directions P s) (hs : 0 ≤ s)
    (u : V n) (hu : N u ≤ 1) : |L u (bary P)| ≤ s := by
  have hc : Continuous (fun x : Points n => L u (coords x)) :=
    (show Continuous (L u) by unfold L; fun_prop).comp coords_cont
  apply le_of_sq_le_sq _ hs
  rw [sq_abs,← L_bary]
  exact ((square_expect P hc).trans (h u)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (nnn _) hu))

theorem Directions.centroid {P Q : Law (Fin n)} {s : ℝ} (h : Directions P s)
    (hQ : Directions Q s) (hs : 0 ≤ s) :
    N (bary P - bary Q) ≤ 2*s := by
  obtain ⟨u,hu,he⟩ := direction (bary P-bary Q)
  rw [← he,L_sub]
  linarith only [(abs_le.mp (h.mean hs u hu)).2,(abs_le.mp (hQ.mean hs u hu)).1]

end Diagonal.Paths
