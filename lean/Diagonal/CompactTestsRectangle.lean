-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsPair
public import Diagonal.CompactTestsMatrix
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

variable {n : ℕ} {f : Density (n+1)} {i j : Fin (n+1)}
variable {F : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {H A d t B ρ κ : ℝ}

/-- Restrict the §4 mean regression error to the two endpoint bands. -/
def pathError (q : Projection f i j F) (v t : ℝ) :=
  ((q.slice t).mean - (q.slice 0).mean - v*t)^2 +
    ((q.slice (-t)).mean - (q.slice 0).mean + v*t)^2

structure PathFit (q : Projection f i j F) (v r : ℝ) : Prop where
  int : IntegrableOn (pathError q v) band
  bound : (∫ t in band, pathError q v t) ≤ r^2

/-- Averaging over the band gives the pure estimate even when the
mean regression error is zero. -/
theorem pure_average (q : Projection f i j F) (E : Expansion (marginal f i) A d)
    (hd : A*d ≤ 1/8) {v r : ℝ} (fit : PathFit q v r) :
    energy F ≤ 1100000000 * A * d + 2000000 * (v^2 + r^2) := by
  let D := 8*(8*A*d) + 32000*(4096*(8*A*d) + 2*(12*v^2))
  have hb (t) (ht : t ∈ band) :
      ((q.slice t).mean - (q.slice (-t)).mean)^2 ≤ 12*v^2 + 3 * pathError q v t := by
    let u := (q.slice t).mean - (q.slice 0).mean - v*t
    let w := (q.slice (-t)).mean - (q.slice 0).mean + v*t
    have h1 : (u-w+2*(v*t))^2 ≤ 3*(u^2+w^2+(2*(v*t))^2) := by
      linarith only [sq_nonneg (u+w),sq_nonneg (u-2*(v*t)),sq_nonneg (w+2*(v*t))]
    have h2 := mul_le_of_le_one_right (sq_nonneg v)
      (show t^2 ≤ 1 by nlinarith [ht.1,ht.2])
    unfold u w at h1
    unfold pathError
    linarith only [h1,h2]
  have hi : IntegrableOn (fun t => D + 192000 * pathError q v t) band :=
    (int_const D).add (Integrable.const_mul fit.int _)
  have he := setIntegral_mono_on (int_const (energy F)) hi measurableSet_Ioo
    (fun t ht => by
      obtain ⟨c⟩ := q.chord E hd ht (hb t ht)
      dsimp only [D]
      linarith only [c.pure q.patch])
  rw [integral_add (int_const D) (Integrable.const_mul fit.int _),integral_const_mul,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at he
  have hv : volume.real band = 1/8 := by norm_num [band,Real.volume_real_Ioo]
  rw [hv] at he
  unfold D at he
  linarith only [he,fit.bound,sq_nonneg v,sq_nonneg r,(abs_nonneg _).trans E.height]

/-- The uniform interior projections of §2, with the slope and mean
regression bounds of (4.1) and the core path estimate of §4. -/
def Paths (B ρ : ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      ∃ (F : Fin (m+1) → Fin (m+1) → ℝ → ℝ → ℝ)
        (v r : Fin (m+1) → Fin (m+1) → ℝ),
      rows v + rows r ≤ C * z B f ∧
      ∀ i j, i ≠ j → F j i = (fun x y => F i j y x) ∧
        ∃ q : Projection f i j (F i j), PathFit q (v i j) (r i j)

def Covariances (B ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Pair f ρ → z B f ≤ d →
      rows (entry f h) ≤ C * z B f

theorem rectangles_of_cov (T : Test h H) (hs : Scalar κ) (hk : 0 < κ)
    (hb : 4 ≤ B) (hm : MarginalExpansion B) (hp : Paths B ρ)
    (he : Covariances B ρ h) : Rectangles B ρ h := by
  obtain ⟨A,d,hA,hd,hex⟩ := hm
  obtain ⟨d₁,C₁,hd₁,hC₁,h₁⟩ := hp
  obtain ⟨d₂,C₂,hd₂,hC₂,h₂⟩ := he
  let L := Real.exp (-1)/4
  let D := H^2 * (8 * Real.exp 2)
  have hL : 0 < L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let C := C₁ + C₂ + 1100000000*A + 2000000 + 1/L + D
  have hi : 0 < 1/L := by positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min (min d ((1/8)/A)) (min d₁ d₂),C,by positivity,hC,?_⟩
  intro m f hf ho hpair hz
  rw [le_min_iff,le_min_iff,le_min_iff] at hz
  obtain ⟨F,v,r,hr,hh⟩ := h₁ f hf ho hpair hz.2.1
  have hz0 := z_nonneg hs hk hb hf ho
  let b := fun i j => Real.sqrt (v i j ^ 2 + r i j ^ 2)
  have heq (i j) : b i j ^ 2 = v i j ^ 2 + r i j ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨(h₂ f hf ho hpair hz.2.2).trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith) hz0),b,
    (fun i j => energy (F i j)),?_,?_⟩
  · have hrow : rows b = rows v + rows r := by
      simp only [rows,heq,Finset.sum_add_distrib]
    rw [hrow]
    exact hr.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hz0)
  intro i j hij
  obtain ⟨hflip,q,hq⟩ := hh i j hij
  obtain ⟨hlo,hdet⟩ := q.rectangle T
  have hzi := zi_bounds hs hk hb hf ho i
  obtain ⟨E⟩ := hex f hf ho i (hzi.2.trans hz.1.1)
  have hsm := (le_div_iff₀' hA).mp (hzi.2.trans hz.1.2)
  refine ⟨energy_nn q.patch,?_,le_trans ?_ hlo,?_⟩
  · have hl := pure_average q E hsm hq
    rw [heq,mul_add C]
    exact hl.trans (add_le_add
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) hzi.1)
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)))
  · change 1/C ≤ L
    rw [div_le_iff₀ hC,mul_comm]
    exact (div_le_iff₀ hL).mp (by unfold C; linarith)
  dsimp only
  rw [hflip]
  exact hdet.trans (mul_le_mul_of_nonneg_right (show D ≤ C by unfold C; linarith)
    (Real.sqrt_nonneg _))

end Diagonal.CompactTests

