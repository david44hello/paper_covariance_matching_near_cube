-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ShellsTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Match.Shells

variable {n : ℕ}

open Escape Affinity OneDim.Projection
theorem mid_location {g : ℝ → ℝ} {p B : ℝ} (h : Profile g p B) (hp : 0 < p) (hB : 1 ≤ B) (hs : B*p ≤ 1) (x : ℝ) :
    ∃ s : ℝ, |s| ≤ 1-B*p ∧
      g ((x+s)/2) ≤ height B * Real.exp 1 * kernel (2*(width B*p)) x := by
  let s := if 0 ≤ x then 1-B*p else -(1-B*p)
  refine ⟨s, ?_, (h.tail_bound hp hB _).trans ?_⟩
  · unfold s
    split <;> simp only [abs_neg,abs_of_nonneg (show 0 ≤ 1-B*p by linarith), le_refl]
  have h1 : |x| + 1 - B*p ≤ 2 * |(x+s)/2| := by
    unfold s
    split
    · rename_i hx
      rw [abs_of_nonneg hx]
      linarith only [le_abs_self ((x+(1-B*p))/2)]
    rename_i hx
    rw [abs_of_neg (lt_of_not_ge hx)]
    linarith only [neg_le_abs ((x+ -(1-B*p))/2)]
  have h2 : excess x ≤ 2 * excess ((x+s)/2) + 2 * (width B*p) := by
    have hw := mul_le_mul_of_nonneg_right (show B ≤ 2 * width B by unfold width; linarith) hp.le
    unfold excess
    refine max_le ?_ ?_
    · linarith only [hw, h1, le_max_left (|(x+s)/2| - 1) (0:ℝ)]
    · have ha : 0 < width B * p := mul_pos (width_pos hB) hp
      positivity
  rw [mul_assoc (height B), kernel, kernel, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (height_pos hB).le
  have ha : 0 < width B * p := mul_pos (width_pos hB) hp
  have hw := width_pos hB
  field_simp
  linarith only [h2]


def pairD (F : Density (n+2)) (i : Fin (n+2)) (k : Fin (n+1)) (x : ℝ) :=
  marginal (sectionAt F i x) k

variable {R : ℝ} {F : Density (n+2)} {K : Set (V (n+2))}

theorem pair_mid (hf : Bounded R F) (i : Fin (n+2)) (k : Fin (n+1))
    (x y s t : ℝ) : pairD F i k x y * pairD F i k s t ≤
      pairD F i k ((x+s)/2) ((y+t)/2) ^ 2 := by
  have hn (u v : ℝ) : 0 ≤ pairD F i k u v :=
    integral_nonneg (((hf.slice i u).slice k v).nn)
  apply mid_of_log (hn x y) (hn s t)
  intro h1 h2
  have ha : (0:ℝ) ≤ 1/2 := by norm_num
  have hab : (1:ℝ)/2+1/2 = 1 := by norm_num
  have c : Chord F F F (1/2) (1/2) :=
    fun _ _ hx hy => ⟨hf.lc.1 hx hy ha ha hab,hf.lc.2 hx hy ha ha hab⟩
  rw [show (x+s)/2 = 1/2*x+1/2*s by ring, show (y+t)/2 = 1/2*y+1/2*t by ring]
  exact bounded_pl ((hf.slice i x).slice k y) ((hf.slice i s).slice k t)
    ((hf.slice i _).slice k _) ha ha hab ((c.sectionAt i x s).sectionAt k y t) h1 h2

theorem pair_row (hf : Bounded R F) (i : Fin (n+2)) (k : Fin (n+1)) (x : ℝ) :
    Integrable (pairD F i k x) ∧ (∫ y, pairD F i k x y) = marginal F i x :=
  ⟨((split_integrable_iff _ k).mpr (hf.slice i x).int).integral_prod_left,
    (integrate_split (hf.slice i x).int k).symm⟩


theorem retained_pair (hK : Body K) (hv : volume.real K = 2^(n+2))
    (i : Fin (n+2)) (k : Fin (n+1)) (s t : ℝ) :
    pairD (retain K) i k s t ^ 2 ≤ pairD (uniform K) i k s t := by
  obtain ⟨R,hf⟩ := body_bounded hK
  have hu := ((retain_bounded hK).slice i s).slice k t
  have hle : pairD (retain K) i k s t ≤ pairD (uniform K) i k s t :=
    integral_mono hu.int ((hf.slice i s).slice k t).int (fun _ => retain_dom hv _)
  have hc : pairD (retain K) i k s t ≤ 1 := by
    refine (integral_mono hu.int (cube_integrable n) ?_).trans_eq (cube_mass _)
    intro y
    refine (retain_le _ _).trans ?_
    rw [cube_split,cube_split]
    have hl (z) : 0 ≤ line z ∧ line z ≤ 1 := by unfold line; split <;> norm_num
    exact (mul_le_of_le_one_left (mul_nonneg (hl t).1 (cube_nonneg y)) (hl s).2).trans
      (mul_le_of_le_one_left (cube_nonneg y) (hl t).2)
  have hp : 0 ≤ pairD (retain K) i k s t := integral_nonneg hu.nn
  nlinarith only [hle,mul_le_of_le_one_right hp hc]

def H := 8 * (height 16 * Real.exp 1)
def W (p : ℝ) := 2 * (width 16 * p)
def J := 2 * (H * (4 * width 16))^2

theorem pair_decay (hK : Body K) (hv : volume.real K = 2^(n+2))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (i : Fin (n+2)) (k : Fin (n+1))
    (hp : 0 < span K i) (x y : ℝ) :
    Real.sqrt (pairD (uniform K) i k x y) ≤ H * kernel (W (span K i)) x := by
  obtain ⟨R,hf⟩ := body_bounded hK
  have hs := span_small hK hv hx i
  obtain ⟨s,hz,ht⟩ := mid_location (profile hK hv hx i) hp (by norm_num) (by linarith) x
  have ha := retained_anchor hK i hp hs hz
  have hn (u v : ℝ) : 0 ≤ pairD (uniform K) i k u v :=
    integral_nonneg (((hf.slice i u).slice k v).nn)
  obtain ⟨hu,hu'⟩ := pair_row (retain_bounded hK) i k s
  obtain ⟨hv',he⟩ := pair_row hf i k ((x+s)/2)
  have hm := midpoint_test (hn x y) hu hv' (hn _) y fun v =>
    (mul_le_mul_of_nonneg_left (retained_pair hK hv i k s v) (hn x y)).trans
      (pair_mid hf i k x y s v)
  rw [hu',he] at hm
  unfold H W
  linarith only [hm, ht, mul_le_mul_of_nonneg_left ha
    (Real.sqrt_nonneg (pairD (uniform K) i k x y))]

def sector (a b : ℝ) (i j : Fin n) : Set (V n) :=
  {z | 1 < |z i| ∧ 1 < |z j| ∧ kernel a (z i) ≤ kernel b (z j)}

theorem sector_meas (a b : ℝ) (i j : Fin n) : MeasurableSet (sector a b i j) := by
  have hm (c : ℝ) (k : Fin n) : Measurable (fun z : V n => kernel c (z k)) := by
    unfold kernel excess
    fun_prop
  exact (measurableTail i).inter ((measurableTail j).inter
    (measurableSet_le (hm a i) (hm b j)))

theorem sector_bound (hK : Body K) (hv : volume.real K = 2^(n+2))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (i j : Fin (n+2)) (hij : i ≠ j)
    (hp : 0 < span K i) (hq : 0 < span K j) :
    (∫ z in sector (W (span K i)) (W (span K j)) i j, uniform K z) ≤
      (H * (4 * width 16))^2 * span K i * span K j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let j := i.succAbove k
  let a := W (span K i)
  let b := W (span K j)
  have hw := width_pos (by norm_num : (1:ℝ) ≤ 16)
  have ha : 0 < a := by unfold a W; positivity
  have hb : 0 < b := by unfold b W j; positivity
  obtain ⟨R,hf⟩ := body_bounded hK
  let A (x : ℝ) := {y | 1 < |y| ∧ kernel a x ≤ kernel b y}
  have hA (x) : MeasurableSet (A x) :=
    measurable_outer.inter (measurableSet_le (measurable_const (a := kernel a x))
      (show Measurable (kernel b) by unfold kernel excess; fun_prop))
  have hrow (x : ℝ) : (∫ y in A x, pairD (uniform K) i k x y) ≤
      2*b*H^2 * kernel a x := by
    have hle := integral_mono_of_nonneg
      (show 0 ≤ᵐ[volume.restrict (A x)] pairD (uniform K) i k x from
        Eventually.of_forall fun y => integral_nonneg (((hf.slice i x).slice k y).nn))
      (((kernel_int_outer hb).mono_set (show A x ⊆ outer from fun y hy => hy.1)).const_mul
        (H^2 * kernel a x)) (by
          filter_upwards [ae_restrict_mem (hA x)] with y hy
          have hn : 0 ≤ pairD (uniform K) i k x y :=
            integral_nonneg (((hf.slice i x).slice k y).nn)
          have hd := pow_le_pow_left₀ (Real.sqrt_nonneg _) (pair_decay hK hv hx i k hp x y) 2
          rw [Real.sq_sqrt hn,mul_pow] at hd
          refine hd.trans ?_
          change H^2 * (kernel a x)^2 ≤ (H^2 * kernel a x) * kernel b y
          rw [sq (kernel a x), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (sq_nonneg _) (kernel_nn _ _)))
    have hsub := setIntegral_mono_set (kernel_int_outer hb) (Eventually.of_forall (kernel_nn _))
      (Eventually.of_forall (show A x ⊆ outer from fun y hy => hy.1))
    rw [integral_const_mul] at hle
    rw [kernel_mass_outer hb] at hsub
    exact (hle.trans (mul_le_mul_of_nonneg_left hsub
      (mul_nonneg (sq_nonneg _) (kernel_nn _ _)))).trans_eq (by ring)
  let B := sector a b i j
  have hm : MeasurableSet B := sector_meas _ _ _ _
  have he (x : ℝ) : marginal (B.indicator (uniform K)) i x =
      outer.indicator (fun u => ∫ y in A u, pairD (uniform K) i k u y) x := by
    by_cases hx' : 1 < |x|
    · rw [indicator_of_mem (show x ∈ outer from hx'), pairD,
        ← cyl_int k (hf.slice i x).int (hA x), ← integral_indicator (cyl_meas k (hA x))]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have he : (insert i x y ∈ B) ↔ y ∈ cyl k (A x) := by
        simp only [B, sector, insert, cyl, A, j, mem_ofPred_eq, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, hx',true_and]
      by_cases hy : y ∈ cyl k (A x)
      · exact (indicator_of_mem (he.mpr hy) (uniform K)).trans (indicator_of_mem hy (sectionAt (uniform K) i x)).symm
      rw [indicator_of_notMem hy]
      exact indicator_of_notMem (mt he.mp hy) _
    rw [indicator_of_notMem (show x ∉ outer from hx')]
    have hz (y : V (n+1)) : sectionAt (B.indicator (uniform K)) i x y = 0 :=
      indicator_of_notMem (fun h => hx' (by simpa [insert] using
        (show insert i x y ∈ B from h).1)) _
    simp [marginal,hz]
  change (∫ z in B, uniform K z) ≤ _
  rw [← integral_indicator hm, integrate_split (hK.isLaw.integrable.indicator hm) i]
  change (∫ x, marginal (B.indicator (uniform K)) i x) ≤ _
  simp_rw [he, integral_indicator measurable_outer]
  have hl := integral_mono_of_nonneg
    (show 0 ≤ᵐ[volume.restrict outer] (fun x => ∫ y in A x, pairD (uniform K) i k x y)
      from Eventually.of_forall fun x => integral_nonneg fun y =>
        integral_nonneg (((hf.slice i x).slice k y).nn))
    ((kernel_int_outer ha).const_mul (2*b*H^2)) (Eventually.of_forall hrow)
  rw [integral_const_mul,kernel_mass_outer ha] at hl
  exact hl.trans_eq (by unfold a b W j; ring)

end Diagonal.Match.Shells

namespace Diagonal.Match.Shells
open Escape
variable {n : ℕ} {K : Set (V (n+1))}

theorem zero_width (hK : Body K) (i : Fin (n+1)) (hz : span K i = 0) :
    K ⊆ {x | |x i| ≤ 1} := by
  have hp : coordEscape (uniform K) i ≤ 0 := (le_add_of_nonneg_left
    (lost_nn (K:=K) i)).trans_eq hz
  have hsub : interior K ⊆ {x | |x i| ≤ 1} := by
    intro x hx
    change |x i| ≤ 1
    by_contra! hh
    have ho : IsOpen (tail i) := isOpen_lt continuous_const (continuous_apply _).abs
    have hm : 0 < volume (tail i ∩ interior K) :=
      (ho.inter isOpen_interior).measure_pos _ ⟨x,hh,hx⟩
    have ht := hm.trans_le (measure_mono (inter_subset_inter (Subset.refl _) interior_subset))
    have hv : 0 < volume.real (tail i ∩ K) :=
      ENNReal.toReal_pos ht.ne' ((measure_mono inter_subset_right).trans_lt hK.1.measure_lt_top).ne
    rw [coordEscape, uniform, setIntegral_indicator hK.1.measurableSet, setIntegral_const,
      smul_eq_mul] at hp
    exact (mul_pos hv (inv_pos.mpr hK.volume_pos)).not_ge hp
  have hc : IsClosed {x : V (n+1) | |x i| ≤ 1} :=
    isClosed_le (continuous_apply _).abs continuous_const
  have hh := closure_minimal hsub hc
  rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2,
    hK.1.isClosed.closure_eq] at hh
  exact hh

theorem cover (hK : Body K) : ∃ j, K ⊆ outerBox (span K) j := by
  obtain ⟨M,hM⟩ := hK.1.isBounded.exists_norm_le
  have h (i : Fin (n+1)) : ∀ᶠ j : ℕ in atTop, ∀ x ∈ K, |x i| ≤ 1 + j * span K i := by
    rcases (span_nn hK i).eq_or_lt with hz|hp
    · exact Eventually.of_forall fun j x hx => by simpa [← hz] using zero_width hK i hz.symm hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (M / span K i))] with j hj x hx
    have hu : |x i| ≤ M := by simpa using (norm_le_pi_norm x i).trans (hM x hx)
    linarith [(div_le_iff₀ hp).mp hj]
  obtain ⟨j,hj⟩ := (eventually_all.mpr h).exists
  exact ⟨j,fun x hx i => hj i x hx⟩

theorem joint (hK : Body K) (hv : volume.real K = 2^(n+1))
    (hx : tv (uniform K) (cube _) ≤ 1/1024) (i j : Fin (n+1)) (hij : i ≠ j) :
    (∫ x in tail i ∩ tail j, uniform K x) ≤ J * span K i * span K j := by
  cases n with
  | zero => exact (hij (by omega)).elim
  | succ n =>
    have hz (u : Fin (n+2)) (hu : 0 = span K u)
        (hs : tail i ∩ tail j ⊆ tail u) : (∫ x in tail i ∩ tail j, uniform K x) ≤ 0 :=
      (setIntegral_mono_set hK.isLaw.integrable.integrableOn
        (Eventually.of_forall hK.isLaw.nonneg) (Eventually.of_forall hs)).trans
        ((le_add_of_nonneg_left (lost_nn (K:=K) u)).trans_eq hu.symm)
    rcases (span_nn hK i).eq_or_lt with h|hp
    · simpa [← h] using hz i h inter_subset_left
    rcases (span_nn hK j).eq_or_lt with h|hq
    · simpa [← h] using hz j h inter_subset_right
    let a := W (span K i)
    let b := W (span K j)
    have he := integral_mono (hK.isLaw.integrable.indicator
      ((measurableTail i).inter (measurableTail j)))
      ((hK.isLaw.integrable.indicator (sector_meas a b i j)).add
        (hK.isLaw.integrable.indicator (sector_meas b a j i))) (by
          intro x
          simp only [Pi.add_apply]
          have hn (S : Set (V (n+2))) : 0 ≤ S.indicator (uniform K) x :=
            indicator_nonneg (fun _ _ => hK.isLaw.nonneg _) _
          by_cases ht : x ∈ tail i ∩ tail j
          · rw [indicator_of_mem ht]
            rcases le_total (kernel a (x i)) (kernel b (x j)) with h|h
            · rw [indicator_of_mem (show x ∈ sector a b i j from ⟨ht.1, ht.2,h⟩)]
              exact le_add_of_nonneg_right (hn _)
            rw [indicator_of_mem (show x ∈ sector b a j i from ⟨ht.2, ht.1,h⟩)]
            exact le_add_of_nonneg_left (hn _)
          rw [indicator_of_notMem ht]
          exact add_nonneg (hn _) (hn _))
    simp only [Pi.add_apply] at he
    rw [integral_indicator ((measurableTail _).inter (measurableTail _)),
      integral_add (hK.isLaw.integrable.indicator (sector_meas _ _ _ _))
        (hK.isLaw.integrable.indicator (sector_meas _ _ _ _)),
      integral_indicator (sector_meas _ _ _ _), integral_indicator (sector_meas _ _ _ _)] at he
    exact (he.trans (add_le_add (sector_bound hK hv hx i j hij hp hq)
      (sector_bound hK hv hx j i hij.symm hq hp))).trans_eq (by unfold J; ring)

end Diagonal.Match.Shells
