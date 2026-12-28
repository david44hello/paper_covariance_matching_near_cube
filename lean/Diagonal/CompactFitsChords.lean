-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactFitsTaylor
public import Diagonal.CompactFitsAnchor
public import Diagonal.CompactFitsIntegral
public import Diagonal.PathsInputs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Diagonal.CompactFits
open Affinity Paths Paths.Transport

variable {n : ℕ} {f : Density (n+1)} {i : Fin (n+1)}
variable {h : ℝ → ℝ} {B C H K R A d δ : ℝ}

variable {r x y : ℝ}

structure Family (f : Density (n+1)) (i : Fin (n+1)) (r R K : ℝ) (h : ℝ → ℝ) where
  S : Sections f i R
  sub : Icc (-r) r ⊆ S.I
  linear : ∀ t ∈ Icc (-r) r, Moment4 (S.A t) id K
  test : ∀ t ∈ Icc (-r) r, Moment4 (S.A t) h K

def data (B R K : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    ∀ {m : ℕ} (f : Density (m+1)), IsLaw f → OnCube f → Small B s f →
      ∀ i, ∀ r : ℝ, 1/2 ≤ r → r < 1 → Nonempty (Family f i r R K h)

/-- Unconditional equality of a projected test expectation under a
representing law with the vector of scalar conditional moments. -/
theorem value {A : Law (Fin n)} (ha : Represents f i x A) (hh : Continuous h) (v : V n) :
    expect A (obs h v) = L v (curve f i h x) := by
  have he (j) : expect A (fun y => h (coordinate j y)) = curve f i h x j :=
    ha.2 (fun y => h (y j)) (hh.comp (continuous_apply _))
  have hi (j : Fin n) : Integrable (fun z => h (coordinate j z)) (A : Measure (Points n)) := test_integrable A (hh.comp (continuous_coordinate j))
  unfold obs project expect
  simp only [coords]
  rw [integral_finsetSum _ fun j _ => (hi j).const_mul (v j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  exact congrArg (v j * ·) (he j)

theorem curve_bdd {S : Sections f i R} (hr : 1/2 ≤ r) (hs : Icc (-r) r ⊆ S.I)
    (hh : Continuous h) (v : V n) :
    ∃ M : ℝ, ∀ t ∈ half, |L v (curve f i h t)| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (obs_cont hh v).abs.continuousOn
  refine ⟨M,fun t ht => ?_⟩
  have ht' := hs (Icc_subset_Icc (neg_le_neg hr) hr ht)
  rw [← value (S.laws _ ht') hh]
  refine abs_integral_le_integral_abs.trans ?_
  have he : (∫ x, |obs h v x| ∂(S.A t : Measure (Points n))) ≤
      ∫ _x, M ∂(S.A t : Measure (Points n)) :=
    integral_mono (test_integrable _ (obs_cont hh v).abs) (integrable_const _)
      (fun x => hM (mem_image_of_mem _ (mem_univ x)))
  simpa using he

theorem loss_obs {O : Law (Fin n)} {P : Joint (Fin n)}
    (p : Shape (potential f i) d δ)
    (hx : x ∈ unit) (hy : y ∈ unit) (hK : 0 ≤ K) (hh : Continuous h)
    {v : V n} (hv : N v ≤ 1)
    (hp : MidTests P O (gap (potential f i) x y)) (h4 : Moment4 O h K) :
    ((expect P fun z => obs h v (Paths.Transport.mid z)) - expect O (obs h v))^2 ≤
      (1+2*K)*δ*(p.U x+p.U y) := by
  let F := fun z => obs h v z - expect O (obs h v)
  have hc := obs_cont hh v
  have h0 : expect O F = 0 := by
    unfold F expect
    rw [integral_sub (test_integrable O hc) (integrable_const _)]
    simp
  have he : expect P (fun z => F (Paths.Transport.mid z)) =
      (expect P fun z => obs h v (Paths.Transport.mid z)) - expect O (obs h v) := by
    unfold F expect
    erw [integral_sub (test_integrable P (hc.comp continuous_mid)) (integrable_const _)]
    simp
  have hq := p.excess hx hy
  rw [← he]
  exact (loss_bound hp (F := F) (hc.sub continuous_const) h0
    (h4 v hv) p.pos p.one (hq.1.trans hq.2)).trans
    (mul_le_mul_of_nonneg_left hq.1 (mul_nonneg (by positivity) p.pos.le))

theorem mean_gap {A B : Law (Fin n)} (hx : Represents f i x A) (hy : Represents f i y B) :
    meanGapSq A B = N (curve f i id x - curve f i id y)^2 := by
  rw [N_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : bary A j = curve f i id x j := hx.2 (fun y => y j) (continuous_apply _)
  have h2 : bary B j = curve f i id y j := hy.2 (fun y => y j) (continuous_apply _)
  simp only [h1,h2,Pi.sub_apply]

def charge (f : Density (n+1)) (i : Fin (n+1)) (g : ℝ → ℝ) (C R x y : ℝ) :=
  C*R*distance g x y ^ 2 + N (curve f i id x - curve f i id y)^2

theorem direct_ordered (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (S : Sections f i R)
    (p : Shape (potential f i) d δ)
    (hx : x ∈ S.I) (hy : y ∈ S.I) (hx' : x ∈ unit) (hy' : y ∈ unit)
    (hxy : x ≤ y) (hh : Continuous h) (hH : 0 ≤ H) (ht : Taylor h H)
    (h4 : Moment4 (S.A ((x+y)/2)) h K) {v : V n} (hv : N v ≤ 1) :
    dev (curve f i h) v x y ^ 2 ≤
      2*((1+2*K)*δ*(p.U x+p.U y)) + 2*(H * charge f i S.g C R x y)^2 := by
  have hm := S.interval.ordConnected.out hx hy
    (show (x+y)/2 ∈ Icc x y from ⟨by linarith,by linarith⟩)
  obtain ⟨P,hP⟩ := section_path (zero_le_one.trans hc.large) hc.projection hc.approximate
    hc.differentiate hf ho hR S hx hy hxy
  have h1 := loss_obs p hx' hy' hK hh hv hP.midpoint h4
  rw [value (S.laws _ hm) hh] at h1
  have h2 := midpoint_obs hh ht hP.endpoints hv
  rw [value (S.laws _ hx) hh,value (S.laws _ hy) hh] at h2
  have h3 : rawCost P ≤ charge f i S.g C R x y := by
    rw [charge,distance,min_eq_left hxy,max_eq_right hxy,← mean_gap (S.laws _ hx) (S.laws _ hy)]
    exact sub_le_iff_le_add.mp hP.upper
  have h5 := pow_le_pow_left₀ (abs_nonneg _)
    (h2.trans (mul_le_mul_of_nonneg_left h3 hH)) 2
  rw [sq_abs] at h5
  let a := (L v (curve f i h x) + L v (curve f i h y))/2
  let b := expect P (fun z => obs h v (Paths.Transport.mid z))
  let c := L v (curve f i h ((x+y)/2))
  have he : (a-c)^2 ≤ 2*(b-c)^2 + 2*(a-b)^2 := by
    linarith only [sq_nonneg (a-2*b+c)]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h5 (by norm_num)))

theorem direct (hc : PathInputs C) (hf : IsLaw f) (ho : OnCube f)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (S : Sections f i R)
    (p : Shape (potential f i) d δ) (hr : r < 1) (hs : Icc (-r) r ⊆ S.I)
    (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r)
    (hh : Continuous h) (hH : 0 ≤ H) (ht : Taylor h H)
    (h4 : ∀ t ∈ Icc (-r) r, Moment4 (S.A t) h K) {v : V n} (hv : N v ≤ 1) :
    dev (curve f i h) v x y ^ 2 ≤
      2*((1+2*K)*δ*(p.U x+p.U y)) + 2*(H * charge f i S.g C R x y)^2 := by
  have hx' : x ∈ unit := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : y ∈ unit := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rcases le_total x y with h|h
  · exact direct_ordered hc hf ho hR hK S p (hs hx) (hs hy) hx' hy' h hh hH ht
      (h4 _ ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩) hv
  have he : charge f i S.g C R x y = charge f i S.g C R y x := by
    rw [charge,charge,distance,distance,min_comm x y,max_comm x y,N_sub]
  rw [dev_symm,add_comm (p.U x),he]
  exact direct_ordered hc hf ho hR hK S p (hs hy) (hs hx) hy' hx' h hh hH ht
    (h4 _ ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩) hv

end Diagonal.CompactFits

