-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsAbsolute
public import Diagonal.Match

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Match.Shells

/-! Exterior widths and shell estimates for §§11–12, with absolute constants.
The threshold is also available for increased constants in the signed comparison. -/

def threshold (C : ℝ) := min (1/1024) (min ((1/2) / C^2) (rate / (128+2*C)))

variable {C : ℝ}

theorem coeff_pos : 0 < coeff := lt_of_lt_of_le (by norm_num) coeff_big

theorem threshold_small (C : ℝ) : threshold C ≤ 1/1024 := min_le_left _ _

theorem threshold_absorb (hC : coeff ≤ C) : C^2 * threshold C ≤ 1/2 := by
  have hc := coeff_pos.trans_le hC
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < C^2)).mp
    ((min_le_right _ _).trans (min_le_left _ _))

theorem threshold_width (hC : coeff ≤ C) : (128+2*C) * threshold C ≤ rate := by
  have hc := coeff_pos.trans_le hC
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 128+2*C)).mp
    ((min_le_right _ _).trans (min_le_right _ _))

def parameters (C : ℝ) (hC : coeff ≤ C) : Params where
  D := threshold C
  C := C
  c := rate
  posD := by
    have hc := coeff_pos.trans_le hC
    have hr := rate_pos
    unfold threshold
    positivity
  posC := coeff_pos.trans_le hC
  posc := rate_pos
  small := (threshold_small _).trans (by norm_num)
  absorb := threshold_absorb hC

theorem coeff_joint : J ≤ coeff := by
  unfold coeff
  linarith only [Real.exp_pos rate,mul_pos cap_pos (Real.exp_pos rate)]

theorem shell_input {n : ℕ} {K : Set (V (n+1))} (hK : Body K)
    (hv : volume.real K = 2^(n+1)) (hC : coeff ≤ C)
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (hs : (∑ i, span K i) ≤ rate) (j : ℕ) :
    ∃ v q : ℝ, 0 ≤ v ∧ v ≤ C * Real.exp (rate * j) ∧
      v * q ≤ C * Real.exp (-3 * rate * j) ∧
      max (frob (score (shell K (span K) j))) (score (shell K (span K) j)).trace ≤
        (∑ i, span K i) * C * ((1 + (j : ℝ))^2 * v * Real.sqrt q) := by
  obtain ⟨hv0,hv1,hq⟩ := envelope (span K) hs j
  have hn : 0 ≤ ∑ i, span K i := Finset.sum_nonneg (fun i _ => span_nn hK i)
  have hc := coeff_pos.trans_le hC
  refine ⟨volBound (span K) j, fracBound j,hv0,
    hv1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),
    hq.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le), ?_⟩
  refine dual (S := shell K (span K) j) hK (fun _ h => h.1.1) (by positivity) (fun A hA => ?_)
  exact (shell_test hK hv hx hs j hA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hn) (by positivity))

theorem count_controls {n : ℕ} {K : Set (V (n+1))} (hK : Body K)
    (hv : volume.real K = 2^(n+1)) (hC : coeff ≤ C)
    (hx : tv (uniform K) (cube _) ≤ threshold C) :
    let l := ∑ i, lost K i
    let b := Escape.total (uniform K)
    let x := tv (uniform K) (cube _)
    (l/4)^2 ≤ x * (l+l^2) ∧ b^2 ≤ C * x * (b + C * (l+b)^2) ∧
    (∑ i, span K i) ≤ (128 + 2*C) * x ∧ (∑ i, span K i) ≤ rate := by
  let l := ∑ i, lost K i
  let b := Escape.total (uniform K)
  let x := tv (uniform K) (cube _)
  have hx' := hx.trans (threshold_small _)
  have hc := coeff_pos.trans_le hC
  have hl : 0 ≤ l := Finset.sum_nonneg fun i _ => lost_nn _
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => Escape.coord_nn hK.isLaw i
  have hab : (∑ i, span K i) = l + b := Finset.sum_add_distrib
  have hr : (l/4)^2 ≤ x * (l+l^2) := low_count hK hv
  have he : b^2 ≤ C * x * (b + C * (l+b)^2) := by
    rw [← hab]
    refine excess_count hK (by linarith [coeff_big]) (fun i k hik => ?_)
    exact (joint hK hv hx' i k hik).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coeff_joint.trans hC)
        (span_nn hK i)) (span_nn hK k))
  have hw : (∑ i, span K i) ≤ (128 + 2*C) * x := by
    rw [hab]
    have ha := (mul_le_mul_of_nonneg_left hx (sq_nonneg C)).trans (threshold_absorb hC)
    exact widths hl hb hc (tv_nonneg _ _) (hx'.trans (by norm_num)) ha hr he
  exact ⟨hr,he,hw,hw.trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans (threshold_width hC))⟩

theorem slice_input {n : ℕ} {K : Set (V (n+1))} (hK : Body K)
    (hv : volume.real K = 2^(n+1)) (hC : coeff ≤ C)
    (hx : tv (uniform K) (cube _) ≤ threshold C) :
    SliceInput C rate K (tv (uniform K) (cube _)) := by
  obtain ⟨hr,he,_,hw⟩ := count_controls hK hv hC hx
  exact ⟨span K,∑ i, lost K i, Escape.total (uniform K),span_nn hK,Finset.sum_add_distrib,
    Finset.sum_nonneg (fun i _ => lost_nn _),
    Finset.sum_nonneg (fun i _ => Escape.coord_nn hK.isLaw i),hr,he,cover hK,
    shell_input hK hv hC (hx.trans (threshold_small _)) hw⟩

open QuadraticMGF in
/-- The absolute integral from §11, in the paper's normalized volume units.
The unit ball of symmetric matrices includes tests on any initial block. -/
theorem absolute_exterior {n : ℕ} {K : Set (V (n+1))} (hK : Body K)
    (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ threshold coeff)
    {A : Mat (n+1)} (ha : ∀ i k, A i k = A k i) (hf : frob A ≤ 1) :
    (∫ x in K \ Q (n+1), |scoreAt A x|) * ((2:ℝ)^(n+1))⁻¹ ≤
      exteriorC coeff rate * tv (uniform K) (cube _) := by
  let x := tv (uniform K) (cube _)
  let D := (128+2*coeff) * x * coeff * (2*coeff)
  let F := fun z => |scoreAt A z|
  have hc := coeff_pos
  have hx0 : 0 ≤ x := tv_nonneg _ _
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨_,_,hw,hs⟩ := count_controls hK hv (le_refl coeff) hx
  have hb (j : ℕ) : avg (shell K (span K) j) F ≤ D * shellWeight rate j := by
    obtain ⟨hn,hu,hq⟩ := envelope (span K) hs j
    refine (shell_abs hK hv (hx.trans (threshold_small _)) hs j ha hf).trans ?_
    unfold D
    rw [mul_assoc _ (2*coeff)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hw hc.le)
      (slice_factor j hn hc.le hu hq) (by positivity) (by positivity)
  have hacc (j : ℕ) : avg (K \ Q (n+1)) F ≤
      (∑ k ∈ Finset.range j, D * shellWeight rate k) + avg (K \ outerBox (span K) j) F := by
    induction j with
    | zero =>
      have he : outerBox (span K) 0 = Q (n+1) := by ext; simp [outerBox,Q]
      simp [he]
    | succ j ih =>
      rw [shell_step hK (span_nn hK) j (show Continuous F from (score_cont A).abs)] at ih
      rw [Finset.sum_range_succ,add_assoc]
      exact ih.trans (add_le_add le_rfl (add_le_add (hb j) le_rfl))
  obtain ⟨N,hN⟩ := cover hK
  have h := hacc N
  rw [Set.sdiff_eq_empty.mpr hN, show avg (∅ : Set (V (n+1))) F = 0 by simp [avg],
    add_zero, ← Finset.mul_sum] at h
  have ht := (shell_summable rate_pos).sum_le_tsum (Finset.range N)
    (fun k _ => by unfold shellWeight; positivity)
  refine (h.trans (mul_le_mul_of_nonneg_left ht hd)).trans_eq ?_
  unfold D x exteriorC
  ring

/-- There are no axes or exterior points in dimension zero. -/
theorem empty_axes (K : Set (V 0)) (hC : coeff ≤ C) :
    SliceInput C rate K (tv (uniform K) (cube _)) := by
  have hsub (j : ℕ) : K ⊆ outerBox 0 j := fun _ _ i => Fin.elim0 i
  refine ⟨0,0,0,fun i => Fin.elim0 i,by simp,le_rfl,le_rfl,by simp,by simp,⟨0,hsub 0⟩,?_⟩
  intro j
  obtain ⟨hv,hv',hq⟩ := envelope (0 : V 0) (by simpa using rate_pos.le) j
  refine ⟨volBound (0 : V 0) j,fracBound j,hv,
    hv'.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),
    hq.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),?_⟩
  simp [shell,frob,Matrix.trace]

theorem slices_of_le (hC : coeff ≤ C) : (parameters C hC).Slices := by
  intro n K hK hv hx
  cases n with
  | zero => exact empty_axes K hC
  | succ m => exact slice_input hK hv hC hx.le

def params : Params := parameters coeff le_rfl

theorem params_large : 96 ≤ params.C := (by norm_num : (96:ℝ) ≤ 2400).trans coeff_big

theorem slices : params.Slices := slices_of_le le_rfl

theorem exists_params : ∃ p : Params, 96 ≤ p.C ∧ p.Slices :=
  ⟨params,params_large,slices⟩

open Asymptotics in
/-- Theorem 11.1 with the exterior estimates and cube moment discharged. -/
theorem matching :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    (∀ u : ∀ k, Density k, (∀ᶠ k in atTop, IsLaw (u k) ∧ Centered (u k)) →
      ((fun k => d (u k)) =o[atTop] (fun k : ℕ => 1 / (Real.sqrt k * Real.log k))) →
      Tendsto (fun k => ec (u k)) atTop (𝓝 0)) :=
  theorem11_1 slices (cubeMoment_of_le params_large)

end Diagonal.Match.Shells
