-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CapOrderSelect

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.CapOrder
open Matrix
open LogConcaveEntropy278.Affine (mat transform)
variable {n : ℕ}

open Crossing (mix swap_mp swap_cube avg)
abbrev PairX (n : ℕ) := V n × V n

def pairWt (z : PairX n) := cube n z.1 * cube n z.2
def E₂ (g : PairX n → ℝ) := ∫ z, g z * pairWt z
def ok (g : PairX n → ℝ) := Integrable (fun z => g z * pairWt z)

variable {g h : PairX n → ℝ}

theorem ok.cont (hg : Continuous g) : ok g := by
  let S := Q n ×ˢ Q n
  have hc : IsCompact S := (Q_body _).1.prod (Q_body _).1
  have he : (fun z => g z * pairWt z) = S.indicator (fun z => g z * (((2:ℝ)^n)⁻¹*((2:ℝ)^n)⁻¹)) := by
    ext z
    by_cases hx : z.1 ∈ Q n
    · by_cases hy : z.2 ∈ Q n
      · rw [indicator_of_mem (show z ∈ S from ⟨hx,hy⟩),pairWt,cube_eq_on hx,cube_eq_on hy]
      · simp [S,pairWt,cube_off_Q z.2 hy,hy]
    · simp [S,pairWt,cube_off_Q z.1 hx,hx]
  unfold ok
  rw [he]
  exact ((hg.mul continuous_const).continuousOn.integrableOn_compact hc).integrable_indicator
    hc.measurableSet

theorem add₂ (hg : ok g) (hh : ok h) :
    E₂ (fun z => g z + h z) = E₂ g + E₂ h := by
  simp only [E₂,add_mul]
  exact integral_add hg hh

theorem mono₂ (hg : ok g) (hh : ok h)
    (hm : ∀ z : PairX n, z.1 ∈ Q n → z.2 ∈ Q n → g z ≤ h z) : E₂ g ≤ E₂ h := by
  apply integral_mono hg hh
  intro z
  by_cases hx : z.1 ∈ Q n
  · by_cases hy : z.2 ∈ Q n
    · exact mul_le_mul_of_nonneg_right (hm z hx hy)
        (mul_nonneg ((cube_isLaw n).nonneg _) ((cube_isLaw n).nonneg _))
    simp [pairWt,cube_off_Q z.2 hy]
  simp [pairWt,cube_off_Q z.1 hx]

theorem swap₂ (I : Finset (Fin n)) (hg : Continuous g) :
    E₂ (fun z => g (Crossing.swap I z)) = E₂ g := by
  have hw (z : PairX n) : pairWt (Crossing.swap I z) = pairWt z := swap_cube I _ _
  have he := integral_map (swap_mp I).measurable.aemeasurable
    (f:=fun z => g z * pairWt z)
    (by rw [(swap_mp I).map_eq]; exact Integrable.aestronglyMeasurable (μ:=volume) (f:=fun z => g z * pairWt z) (ok.cont hg))
  rw [(swap_mp I).map_eq] at he
  simp only [hw] at he
  exact he.symm

def res (f : V n → ℝ) (I : Finset (Fin n)) (z : PairX n) := f (mix I z.1 z.2)
@[fun_prop] theorem res_cont {f : V n → ℝ} (hf : Continuous f) (I : Finset (Fin n)) :
    Continuous (res f I) := hf.comp (Crossing.swap I).continuous_of_finiteDimensional.fst

def fluct (f : V n → ℝ) (I : Finset (Fin n)) (z : PairX n) := (f z.1 - res f I z)^2

@[fun_prop] theorem fluct_cont {f : V n → ℝ} (hf : Continuous f) (I : Finset (Fin n)) :
    Continuous (fluct f I) := by unfold fluct; fun_prop

theorem efron {f : V n → ℝ} (hf : Continuous f) (I : Finset (Fin n)) :
    E₂ (fluct f I) ≤ ∑ i ∈ I, E₂ (fluct f {i}) := by
  induction I using Finset.induction_on with
  | empty =>
    have h (z : PairX n) : mix ∅ z.1 z.2 = z.1 := by ext; simp [mix]
    simp [E₂,fluct,res,h]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    have H (z : PairX n) :
        fluct f (insert i I) z + fluct f (insert i I) (Crossing.swap {i} z) ≤
          (fluct f {i} z + fluct f {i} (Crossing.swap I z)) +
          (fluct f I z + fluct f I (Crossing.swap {i} z)) := by
      have e1 : res f (insert i I) (Crossing.swap {i} z) = res f I z := by
        apply congrArg f
        ext j
        by_cases h : j = i
        · subst j; simp [Crossing.swap,mix,hi]
        simp [Crossing.swap,mix,h]
      have e2 : res f {i} (Crossing.swap I z) = res f (insert i I) z := by
        apply congrArg f
        ext j
        by_cases h : j = i
        · subst j; simp [Crossing.swap,mix,hi]
        simp [Crossing.swap,mix,h]
      have e3 : res f I (Crossing.swap {i} z) = res f (insert i I) z := by
        apply congrArg f
        ext j
        by_cases h : j = i
        · subst j; simp [Crossing.swap,mix,hi]
        simp [Crossing.swap,mix,h]
      unfold fluct
      rw [e1,e2,e3]
      change (f z.1 - res f (insert i I) z)^2 + (res f {i} z - res f I z)^2 ≤
        ((f z.1 - res f {i} z)^2 + (res f I z - res f (insert i I) z)^2) +
        ((f z.1 - res f I z)^2 + (res f {i} z - res f (insert i I) z)^2)
      linarith only [sq_nonneg (f z.1 + res f (insert i I) z - res f I z - res f {i} z)]
    have hc (J : Finset (Fin n)) := (Crossing.swap J).continuous_of_finiteDimensional
    have HT := mono₂ (ok.cont (by fun_prop)) (ok.cont (by fun_prop)) (fun z _ _ => H z)
    repeat rw [add₂ (ok.cont (by fun_prop)) (ok.cont (by fun_prop))] at HT
    rw [swap₂ _ (fluct_cont hf _),swap₂ _ (fluct_cont hf _),swap₂ _ (fluct_cont hf _)] at HT
    linarith


def dec (f : V n → ℝ) (i : Fin n) (z : PairX n) :=
  (max 0 (f z.1 - res f {i} z))^2
@[fun_prop] theorem dec_cont {f : V n → ℝ} (hf : Continuous f) (i : Fin n) :
    Continuous (dec f i) := by unfold dec; fun_prop

theorem variance {f : V n → ℝ} (hf : Continuous f) {K : ℝ}
    (hk : ∀ x ∈ Q n, ∀ y ∈ Q n, (∑ i, dec f i (x,y)) ≤ K) :
    E₂ (fluct f Finset.univ) ≤ 2*K := by
  have he (i : Fin n) : E₂ (fluct f {i}) = 2 * E₂ (dec f i) := by
    have h (z : PairX n) : fluct f {i} z = dec f i z + dec f i (Crossing.swap {i} z) := by
      have h1 : res f {i} (Crossing.swap {i} z) = f z.1 := congrArg (fun t : PairX n => f t.1)
        (Crossing.swap_inv {i} z)
      unfold fluct dec
      rw [h1]
      change _ = _ + (max 0 (res f {i} z - f z.1))^2
      rcases le_total (f z.1) (res f {i} z) with h|h
      · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
      rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
    have hc : Continuous (fun z => dec f i (Crossing.swap {i} z)) := (dec_cont hf i).comp (Crossing.swap {i}).continuous_of_finiteDimensional
    rw [show fluct f {i} = _ from funext h,add₂ (ok.cont (dec_cont hf i))
      (ok.cont hc),swap₂ _ (dec_cont hf _),two_mul]
  have hconst : E₂ (fun _ : PairX n => K) = K := by
    unfold E₂ pairWt
    rw [integral_const_mul, Measure.volume_eq_prod,integral_prod_mul,
      (cube_isLaw n).mass,one_mul,mul_one]
  have hh := mono₂ (g:=fun z => ∑ i, dec f i z) (h:=fun _ => K)
    (ok.cont (by fun_prop)) (ok.cont continuous_const) (fun z hx hy => hk _ hx _ hy)
  rw [hconst] at hh
  have hsum : E₂ (fun z => ∑ i, dec f i z) = ∑ i, E₂ (dec f i) := by
    simp only [E₂,Finset.sum_mul]
    exact integral_finsetSum _ fun i _ => ok.cont (dec_cont hf i)
  rw [hsum] at hh
  apply (efron hf _).trans
  simp_rw [he,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Diagonal.Transition.CapOrder
