-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsBounds
public import Diagonal.CompactTestsLinear
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests
open Affinity

namespace FromPaths
open Diagonal.Paths
variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
  {s e C H B ρ κ A J : ℝ} {h : ℝ → ℝ}

theorem row_mean (D : Diagonal.Paths.Row f i s e) {t : ℝ} (ht : t ∈ D.S.I) (j : Fin n) :
    D.M t j = mean (cond f i t) j :=
  (D.S.laws _ ht).2 (fun y => y j) (continuous_apply j)

theorem row_pure {F : ℝ → ℝ → ℝ} (j : Fin n)
    (q : Projection f i (i.succAbove j) F)
    (hq : ∀ t, |t| ≤ 3/4 → (q.slice t).mean = mean (cond f i t) j)
    (D : Diagonal.Paths.Row f i s e) {t : ℝ}
    (ht : t ∈ band) (ht' : t ∈ D.S.I) (ht'' : -t ∈ D.S.I)
    {d : ℝ} (E : Expansion (marginal f i) A d) (hd : A*d ≤ 1/8) :
    CompactTests.energy F ≤ 1100000000*A*d + 64000*(delta D t j)^2 := by
  have hab : |t| ≤ 3/4 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
  have he : (q.slice t).mean - (q.slice (-t)).mean = delta D t j := by
    rw [hq _ hab,hq _ (by rwa [abs_neg] : |-t| ≤ 3/4),← row_mean D ht',← row_mean D ht'']
    rfl
  obtain ⟨c⟩ := q.chord E hd ht (β := (delta D t j)^2) (by rw [he])
  linarith only [c.pure q.patch,(abs_nonneg _).trans E.height]

theorem rectangles (T : CompactTests.Test h J) (hs : Scalar κ) (hk : 0 < κ) (hb : 4 ≤ B)
    (hm : MarginalExpansion B) (hc : PathInputs C) (ht : WithTest B ρ h)
    (hp : FlatPairs B ρ) : Rectangles B ρ h := by
  obtain ⟨A,d,hA,hd,hex⟩ := hm
  obtain ⟨H,d₁,hH,hd₁,h₁⟩ := ht
  obtain ⟨d₂,hd₂,h₂⟩ := hp
  have hC := hc.large
  have hH0 : 0 < H := by linarith
  have h0 : 0 < offCost H C := by unfold offCost coeff; positivity
  let L := Real.exp (-1)/4
  let D := J^2 * (8 * Real.exp 2)
  have hL : 0 < L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let K := factor H C + 1100000000*A + 64000 + 1/L + D
  have hF : 0 ≤ factor H C := by unfold factor; positivity
  have hi : 0 < 1/L := by positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (min (min d ((1/8)/A)) (min d₁ d₂))
    (min (((1/128)^2)/H) (1/(offCost H C * H))),K,by positivity,hK,?_⟩
  intro m f hf ho hpair hz
  simp only [le_min_iff] at hz
  obtain ⟨u,hu⟩ := h₁ f hf ho hpair hz.1.2.1
  obtain ⟨F,hq⟩ := h₂ f hf ho hpair hz.1.2.2
  obtain ⟨hmix,t,ht',hdisp⟩ := joint_bounds u hc hf ho
    ((le_div_iff₀' hH0).mp hz.2.1)
    (by rw [← mul_assoc]; exact (le_div_iff₀' (mul_pos h0 hH0)).mp hz.2.2)
  rw [hu] at hmix
  let b : Fin (m+1) → V (m+1) := fun i : Fin (m+1) => i.insertNth (0:ℝ) (delta (u.D i) (t i))
  have hz0 := z_nonneg hs hk hb hf ho
  have hl : factor H C * z B f ≤ K * z B f :=
    mul_le_mul_of_nonneg_right (by unfold K; linarith) hz0
  refine ⟨hmix.trans hl,b,(fun i j => CompactTests.energy (F i j)),?_,?_⟩
  · simp only [N_sq] at hdisp
    simpa only [rows,b,Fin.insertNth_apply_succAbove] using hdisp.trans hl
  intro i j hij
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨hswap,q,hmean⟩ := hq i k
  obtain ⟨hlo,hdet⟩ := q.rectangle T
  have hzi := zi_bounds hs hk hb hf ho i
  obtain ⟨E⟩ := hex f hf ho i (hzi.2.trans hz.1.1.1)
  have hsm := (le_div_iff₀' hA).mp (hzi.2.trans hz.1.1.2)
  refine ⟨CompactTests.energy_nn q.patch,?_,le_trans ?_ hlo,?_⟩
  · obtain ⟨ht1,ht2,ht3⟩ := ht' i
    have hh := row_pure k q hmean (u.D i) ht1 ht2 ht3 E hsm
    simp only [b,Fin.insertNth_apply_succAbove,mul_add K]
    exact hh.trans (add_le_add
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) hzi.1)
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)))
  · change 1/K ≤ L
    rw [div_le_iff₀ hK,mul_comm]
    exact (div_le_iff₀ hL).mp (by unfold K; linarith)
  dsimp only
  rw [hswap]
  exact hdet.trans (mul_le_mul_of_nonneg_right (show D ≤ K by unfold K; linarith)
    (Real.sqrt_nonneg _))

end FromPaths
end Diagonal.CompactTests

