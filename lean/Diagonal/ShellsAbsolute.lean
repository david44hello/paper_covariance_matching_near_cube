-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open QuadraticMGF

theorem fraction_mono {S T : Set (V n)} (hs : S ⊆ T) (ht : T ⊆ Q n) :
    fraction S ≤ fraction T :=
  mul_le_mul_of_nonneg_right (measureReal_mono hs
    ((measure_mono ht).trans_lt (Q_body _).1.measure_lt_top).ne) (by positivity)

/-- The positive and negative parts of the test may be restricted to closed
sets. Their common zero set contributes exactly zero. -/
theorem avg_abs {S : Set (V n)} (hs : S ⊆ Q n) (hc : IsClosed S)
    {F : Density n} (hf : Continuous F) {d : ℝ}
    (hp : ∀ T ⊆ S, IsClosed T → avg T F ≤ d)
    (hn : ∀ T ⊆ S, IsClosed T → avg T (fun y => -F y) ≤ d) :
    avg S (fun y => |F y|) ≤ d+d := by
  let P := S ∩ {x | 0 ≤ F x}
  let N := S ∩ {x | F x ≤ 0}
  have hp' : IsClosed P := hc.inter (isClosed_le continuous_const hf)
  have hn' : IsClosed N := hc.inter (isClosed_le hf continuous_const)
  have hi : IntegrableOn F P := int_c (inter_subset_left.trans hs) hf
  have hj : IntegrableOn (fun x => -F x) N := int_c (inter_subset_left.trans hs) hf.neg
  have he : S.indicator (fun x => |F x|) =
      fun x => P.indicator F x + N.indicator (fun z => -F z) x := by
    funext x
    by_cases hx : x ∈ S
    · rcases lt_trichotomy (F x) 0 with h|h|h
      · simp [P,N,hx,abs_of_neg h,h.not_ge,h.le]
      · simp [P,N,hx,h]
      simp [P,N,hx,abs_of_pos h,h.not_ge,h.le]
    simp [P,N,hx]
  refine le_trans ?_ (add_le_add (hp P inter_subset_left hp') (hn N inter_subset_left hn'))
  unfold avg
  rw [← integral_indicator hc.measurableSet,he,
    integral_add (hi.integrable_indicator hp'.measurableSet)
      (hj.integrable_indicator hn'.measurableSet),
    integral_indicator hp'.measurableSet,integral_indicator hn'.measurableSet,add_mul]

theorem transverse_abs {S : Set (V n)} (hs : S ⊆ Q n) (hc : IsClosed S)
    {s : V n} {D : ℝ} (h : Sizes s D) {A : Mat (n+1)}
    (ha : ∀ i j, A i j = A j i) (hf : frob A ≤ 1) (i : Fin (n+1)) {t : ℝ} (ht : |t| ≤ D) :
    avg S (fun y => |scoreAt A (insert i t (dil s y))|) ≤
      600 * D^2 * Real.sqrt (fraction S) := by
  let d := 300 * D^2 * Real.sqrt (fraction S)
  have hb (B : Mat (n+1)) (hb : ∀ i j, B i j = B j i) (hu : frob B ≤ 1)
      (T : Set (V n)) (hT : T ⊆ S) (hcT : IsClosed T) :
      avg T (fun y => scoreAt B (insert i t (dil s y))) ≤ d := by
    refine (transverse (hT.trans hs) hcT h (A := B) ⟨hb,Or.inl hu⟩
      (Or.inl hu) i ht).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (fraction_mono hT hs)) (by positivity)
  have hn : frob (-A) ≤ 1 := by simpa [frob] using hf
  have ha' : ∀ i j, (-A) i j = (-A) j i := by
    intro j k
    simp only [Matrix.neg_apply, ha j k]
  have he (x) : scoreAt (-A) x = -scoreAt A x := by
    simpa using score_smul (-1) A x
  have hcF : Continuous (fun y => scoreAt A (insert i t (dil s y))) :=
    (score_cont A).comp ((insert_cont i t).comp (dil_cont s))
  refine (avg_abs hs hc hcF (hb A ha hf) ?_).trans_eq (by unfold d; ring)
  intro T hT hcT
  simpa only [he] using hb (-A) ha' hn T hT hcT

variable {K : Set (V (n+1))}

theorem shell_abs (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (hs : (∑ i, span K i) ≤ rate)
    (j : ℕ) {A : Mat (n+1)} (ha : ∀ i k, A i k = A k i) (hf : frob A ≤ 1) :
    avg (shell K (span K) j) (fun x => |scoreAt A x|) ≤
      (∑ i, span K i) * coeff * ((1+(j:ℝ))^2 * volBound (span K) j * Real.sqrt (fracBound j)) := by
  apply integrate_shell hK hv hx hs j (score_cont A).abs
  intro S s D hS hc _ hd i t ht
  exact transverse_abs hS hc hd ha hf i ht

theorem shell_step {m : ℕ} {L : Set (V m)} (hL : Body L) {α : V m} (ha : ∀ i, 0 ≤ α i)
    (j : ℕ) {F : Density m} (hf : Continuous F) :
    avg (L \ outerBox α j) F =
      avg (shell L α j) F + avg (L \ outerBox α (j+1)) F := by
  have hsub : outerBox α j ⊆ outerBox α (j+1) := fun _ hx i => (hx i).trans (rad_mono ha j i)
  have he : (L \ outerBox α j) \ outerBox α (j+1) = L \ outerBox α (j+1) := by
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mt (@hsub x) h.2⟩,h.2⟩⟩
  have hi : IntegrableOn F (L \ outerBox α j) :=
    (hf.continuousOn.integrableOn_compact hL.1).mono_set sdiff_subset
  have hh := integral_inter_add_sdiff (box_meas α (j+1)) hi
  rw [he] at hh
  unfold avg shell
  rw [← add_mul,hh]

end Diagonal.Match.Shells
