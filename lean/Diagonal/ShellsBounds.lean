-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open QuadraticMGF
open Escape (height width excess kernel)

def rate : ℝ := 1 / 256
def coeff : ℝ := 2400 + J + Real.exp rate + 2 * height 16 * Real.exp rate

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem cap_pos : 0 < height 16 := Escape.height_pos (by norm_num)
theorem J_nn : 0 ≤ J := by unfold J; positivity
theorem coeff_big : 2400 ≤ coeff := by
  unfold coeff
  linarith only [J_nn, Real.exp_pos rate, mul_pos cap_pos (Real.exp_pos rate)]

def volBound (α : V n) (j : ℕ) : ℝ :=
  Real.exp ((1+(j:ℝ)) * ∑ i, α i)

def fracBound (j : ℕ) : ℝ := min 1 (2 * height 16 * Real.exp (-4 * rate * j))

theorem envelope (α : V n) (hs : (∑ i, α i) ≤ rate) (j : ℕ) :
    0 ≤ volBound α j ∧ volBound α j ≤ coeff * Real.exp (rate * j) ∧
    volBound α j * fracBound j ≤ coeff * Real.exp (-3 * rate * j) := by
  have hv : volBound α j ≤ Real.exp rate * Real.exp (rate * j) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+(j:ℝ) by positivity)]
  have hc : Real.exp rate ≤ coeff := by
    unfold coeff
    linarith only [J_nn,mul_pos cap_pos (Real.exp_pos rate)]
  refine ⟨(Real.exp_pos _).le,
    hv.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le),?_⟩
  have hd : 2 * height 16 * Real.exp rate ≤ coeff := by
    unfold coeff
    linarith only [J_nn,Real.exp_pos rate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  refine (mul_le_mul hv (min_le_right _ _) ?_ (by positivity)).trans_eq ?_
  · have := cap_pos
    positivity
  rw [show -3 * rate * (j:ℝ) = rate*j + -4*rate*j by ring, Real.exp_add]
  ring

variable {K : Set (V (n+1))}

theorem shell_height (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024)
    (j : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ band (span K) j i) :
    Affinity.marginal (uniform K) i t ≤ height 16 * Real.exp (-4 * rate * j) := by
  obtain ⟨h1,h2⟩ := mem_band.mp ht
  have hp : 0 < span K i := by
    unfold rad at h1 h2
    push_cast at h1
    linarith
  refine ((profile hK hv hx i).tail_bound hp (by norm_num) t).trans ?_
  apply mul_le_mul_of_nonneg_left _ cap_pos.le
  unfold kernel
  apply Real.exp_le_exp.mpr
  rw [neg_le,neg_mul,neg_mul,neg_neg]
  have hw : 0 < width 16 * span K i := mul_pos (Escape.width_pos (by norm_num)) hp
  rw [le_div_iff₀ hw]
  unfold rate width
  unfold rad at h2
  exact le_trans (by linarith only [h2]) (le_max_left (|t|-1) (0:ℝ))

theorem fraction_bound (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024)
    (j : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ band (span K) j i) :
    fraction (sectionQ K (side (span K) j i) i t) ≤ fracBound j := by
  let s := side (span K) j i
  let S := sectionQ K s i t
  have hs (k) : 1 ≤ s k := (side_bounds (span_nn hK) j i k).1
  refine le_min ?_ ?_
  · have hm := measureReal_mono (μ:=volume) (show S ⊆ Q n from inter_subset_left)
      (Q_body _).1.measure_lt_top.ne
    rw [volume_Q] at hm
    exact (mul_le_mul_of_nonneg_right hm (show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hl := section_mass hK hv (fun k => zero_lt_one.trans_le (hs k)) i t
  have hprod : 1 ≤ ∏ k, s k := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1)) (fun k _ => hs k)
  refine (le_mul_of_one_le_left (frac_nn S) hprod).trans (hl.trans ?_)
  rw [mul_assoc 2 (height 16)]
  exact mul_le_mul_of_nonneg_left (shell_height hK hv hx j i ht) (by norm_num)

end Diagonal.Match.Shells

namespace Diagonal.Match.Shells
open QuadraticMGF
variable {n : ℕ} {K : Set (V (n+1))}

/-- Integrate a transverse bound in the first-exit coordinate, then sum
over the disjoint pieces. The volume and fraction depend on the actual slice. -/
theorem integrate_shell (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (hs : (∑ i, span K i) ≤ rate)
    (j : ℕ) {F : Density (n+1)} (hf : Continuous F)
    (hF : ∀ {S : Set (V n)} {s : V n} {D : ℝ}, S ⊆ Q n → IsClosed S → Convex ℝ S →
      Sizes s D → ∀ (i : Fin (n+1)) {t : ℝ}, |t| ≤ D →
      avg S (fun y => F (insert i t (dil s y))) ≤ 600 * D^2 * Real.sqrt (fraction S)) :
    avg (shell K (span K) j) F ≤
      (∑ i, span K i) * coeff * ((1+(j:ℝ))^2 * volBound (span K) j * Real.sqrt (fracBound j)) := by
  have hs1 := hs.trans (by norm_num [rate] : rate ≤ 1)
  rw [avg_pieces hK _ _ hf,mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine avg_piece hK (span_nn hK) _ _ hf fun t ht => ?_
  let s := side (span K) j i
  let S := sectionQ K s i t
  have hl (k) : 0 < s k := zero_lt_one.trans_le (side_bounds (span_nn hK) j i k).1
  have hp : 0 ≤ ∏ k, s k := (Finset.prod_pos (fun k _ => hl k)).le
  have hu : |t| ≤ 2 * (1+(j:ℝ)) :=
    (mem_band.mp ht).1.trans (rad_upper (span_nn hK) hs1 _ _)
  have hb := hF (show S ⊆ Q n from inter_subset_left)
    (section_closed hK s i t) (section_convex hK s i t)
    (side_sizes (span_nn hK) hs1 j i) i hu
  refine (mul_le_mul_of_nonneg_left hb hp).trans ?_
  have hq := Real.sqrt_le_sqrt (fraction_bound hK hv hx j i ht)
  have hV : (∏ k, s k) ≤ volBound (span K) j := side_vol (span_nn hK) j i
  have he := mul_le_mul hV hq (Real.sqrt_nonneg _) (hp.trans hV)
  have hC := mul_le_mul coeff_big he (mul_nonneg hp (Real.sqrt_nonneg _))
    (by linarith [coeff_big])
  convert mul_le_mul_of_nonneg_left hC (sq_nonneg (1+(j:ℝ))) using 1 <;> ring

theorem shell_test (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (hs : (∑ i, span K i) ≤ rate)
    (j : ℕ) {A : Mat (n+1)} (ha : Test A) :
    avg (shell K (span K) j) (scoreAt A) ≤
      (∑ i, span K i) * coeff * ((1+(j:ℝ))^2 * volBound (span K) j * Real.sqrt (fracBound j)) := by
  apply integrate_shell hK hv hx hs j (score_cont A)
  intro S s D hS hc hcv hd i t ht
  refine (transverse hS hc hd ha (Or.inr hcv) i ht).trans ?_
  gcongr
  norm_num

variable {m : ℕ} {L S : Set (V m)}

theorem pairing (hL : Body L) (hs : S ⊆ L) (A : Mat m) :
    avg S (scoreAt A) = ∑ i, ∑ k, A i k * score S i k := by
  let q (i k : Fin m) (x : V m) := 3 * (x i * x k) - (1 : Mat m) i k
  have hi (i k) : IntegrableOn (fun x => A i k * q i k x) S :=
    ((show Continuous (fun x => A i k * q i k x) by unfold q; fun_prop
      ).continuousOn.integrableOn_compact hL.1).mono_set hs
  have hi' (i) : IntegrableOn (fun x => ∑ k, A i k * q i k x) S :=
    integrable_finsetSum _ (fun k _ => hi i k)
  unfold avg scoreAt
  rw [integral_finsetSum _ (fun i _ => hi' i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => hi i k), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [score,Matrix.of_apply]
  rw [integral_const_mul,integral_mul_const,mul_assoc]

theorem dual (hL : Body L) (hs : S ⊆ L) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ A : Mat m, Test A → avg S (scoreAt A) ≤ D) :
    max (frob (score S)) (score S).trace ≤ D := by
  refine max_le ?_ ?_
  · let B := score S
    rcases le_or_gt (frob B) 0 with hz|hp
    · exact hz.trans hd
    let A := (frob B)⁻¹ • B
    have ht : Test A := by
      constructor
      · intro i k
        simp only [A,B,Matrix.smul_apply,smul_eq_mul]
        rw [score_symm S i k]
      left
      have he : frob A ^ 2 = 1 := by
        rw [frob_sq]
        simp only [A,Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← frob_sq]
        rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]
      nlinarith
    have hh := h A ht
    rw [pairing hL hs] at hh
    change (∑ i, ∑ k, A i k * B i k) ≤ D at hh
    simp only [A,Matrix.smul_apply,smul_eq_mul,mul_assoc,← sq,← Finset.mul_sum,← frob_sq] at hh
    rw [sq,inv_mul_cancel_left₀ hp.ne'] at hh
    exact hh
  have ht : Test (1 : Mat m) := ⟨fun i k => by simp [Matrix.one_apply,eq_comm],Or.inr rfl⟩
  have hh := h 1 ht
  rw [pairing hL hs] at hh
  simpa [Matrix.trace,Matrix.one_apply,ite_mul] using hh

end Diagonal.Match.Shells
