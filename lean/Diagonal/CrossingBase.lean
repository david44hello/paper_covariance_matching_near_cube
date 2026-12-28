-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeBound
public import Diagonal.LinearProduct
public import Diagonal.CapExistence
public import Diagonal.TransitionRatio
public import Diagonal.MatchRows

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

def avg (f : Density n) := ∫ x, f x * cube n x
def Good (f : Density n) := Integrable (fun x => f x * cube n x)

theorem good_cont {f : Density n} (h : Continuous f) : Good f := by
  simpa only [Good, mul_comm (cube n _)] using cube_test h

theorem good_bdd {f : Density n} (h : Measurable f) {K : ℝ}
    (hb : ∀ x, |f x| ≤ K) : Good f := by
  refine ((cube_isLaw n).integrable.const_mul K).mono'
    (h.aestronglyMeasurable.mul (cube_isLaw n).integrable.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((cube_isLaw n).nonneg x)]
  exact mul_le_mul_of_nonneg_right (hb x) ((cube_isLaw n).nonneg x)

theorem avg_mono {f g : Density n} (hf : Good f) (hg : Good g)
    (h : ∀ x ∈ Q n, f x ≤ g x) : avg f ≤ avg g := by
  apply integral_mono hf hg
  intro x
  by_cases hx : x ∈ Q n
  · exact mul_le_mul_of_nonneg_right (h x hx) ((cube_isLaw n).nonneg x)
  · simp [Linear.cube_off n x hx]

theorem avg_const (n : ℕ) (c : ℝ) : avg (fun _ : V n => c) = c := by
  rw [avg, integral_const_mul, (cube_isLaw n).mass, mul_one]

variable {f g : Density n}

theorem avg_add (hf : Good f) (hg : Good g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, add_mul]
  exact integral_add hf hg

theorem avg_sub (hf : Good f) (hg : Good g) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sub_mul]
  exact integral_sub hf hg

theorem avg_mul (c : ℝ) (f : Density n) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, mul_assoc, integral_const_mul]

theorem avg_sum {α : Type*} (s : Finset α) (f : α → Density n)
    (h : ∀ i ∈ s, Good (f i)) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Finset.sum_mul]
  exact integral_finsetSum s h

theorem avg_err {b : Density n} (hf : Good f) (hg : Good g) (hb : Good b)
    (h : ∀ x ∈ Q n, |f x - g x| ≤ b x) : |avg f - avg g| ≤ avg b := by
  rw [← avg_sub hf hg]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ hb ?_)
  · simp only [sub_mul]
    exact (Integrable.sub hf hg).abs
  intro x
  by_cases hx : x ∈ Q n
  · dsimp only
    rw [abs_mul, abs_of_nonneg ((cube_isLaw n).nonneg x)]
    exact mul_le_mul_of_nonneg_right (h x hx) ((cube_isLaw n).nonneg x)
  · simp [Linear.cube_off n x hx]

def mix (J : Finset (Fin n)) (x y : V n) : V n := fun i => if i ∈ J then y i else x i

def swap (J : Finset (Fin n)) : V n × V n →ₗ[ℝ] V n × V n where
  toFun z := (mix J z.1 z.2, mix J z.2 z.1)
  map_add' x y := by ext i <;> simp [mix] <;> split <;> rfl
  map_smul' c x := by ext i <;> simp [mix]

theorem swap_inv (J : Finset (Fin n)) : Function.Involutive (swap J) := by
  intro z
  ext i <;> by_cases hi : i ∈ J <;> simp [swap, mix, hi]

theorem swap_mp (J : Finset (Fin n)) :
    MeasurePreserving (swap J) volume volume := by
  have h : (swap J).comp (swap J) = LinearMap.id := LinearMap.ext (swap_inv J)
  have hd : |(swap J).det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sq, ← LinearMap.det_comp, h, LinearMap.det_id, Real.sqrt_one]
  have hm := (swap J).continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  have he : (swap J) ⁻¹' s = (swap J) '' s := by
    ext z
    exact ⟨fun hz => ⟨_,hz,swap_inv J z⟩, by
      rintro ⟨x,hx,rfl⟩
      simpa [Set.mem_preimage, swap_inv J x] using hx⟩
  let : Measure.IsAddHaarMeasure ((volume : Measure (V n)).prod (volume : Measure (V n))) :=
    {}
  rw [Measure.map_apply hm hs, he, Measure.volume_eq_prod, Measure.addHaar_image_linearMap, hd, ENNReal.ofReal_one, one_mul]

theorem swap_cube (J : Finset (Fin n)) (x y : V n) :
    cube n (mix J x y) * cube n (mix J y x) = cube n x * cube n y := by
  simp only [← Linear.box_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [mix, hi, mul_comm]

/-- Revealing the complement of J and resampling J with a second independent cube. -/
theorem resample (J : Finset (Fin n)) (hf : Good f) :
    Good (fun x => avg (fun y => f (mix J x y))) ∧
    avg (fun x => avg (fun y => f (mix J x y))) = avg f := by
  let F := fun z : V n × V n => f z.1 * cube n z.1 * cube n z.2
  have hi : Integrable F := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod hf (cube_isLaw n).integrable
  have hi' := (swap_mp J).integrable_comp_of_integrable hi
  have he : (∫ z, F (swap J z)) = avg f := by
    refine (integral_map (swap_mp J).measurable.aemeasurable
      (by rw [(swap_mp J).map_eq]; exact hi.aestronglyMeasurable)).symm.trans ?_
    rw [(swap_mp J).map_eq, Measure.volume_eq_prod, integral_prod_mul
      (fun x => f x * cube n x) (cube n), (cube_isLaw n).mass, mul_one]
    rfl
  have hxy (x y : V n) : F (swap J (x,y)) = f (mix J x y) * cube n y * cube n x := by
    change f (mix J x y) * cube n (mix J x y) * cube n (mix J y x) = _
    rw [mul_assoc, swap_cube, mul_comm (cube n x), mul_assoc]
  rw [Measure.volume_eq_prod] at hi' he
  have hj := hi'.integral_prod_left
  rw [integral_prod (fun z => F (swap J z)) hi'] at he
  simp only [Function.comp_apply, hxy, integral_mul_const] at hj he
  exact ⟨hj,he⟩

def flag (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem flag_mem (p : Prop) [Decidable p] : flag p ∈ Icc (0 : ℝ) 1 := by
  unfold flag
  split <;> simp

def chance (t g : ℝ) := ∫ y : ℝ, flag (t < |y + g|) * Linear.box y

theorem chance_mem (t g : ℝ) : chance t g ∈ Icc (0 : ℝ) 1 := by
  let s := {y : ℝ | t < |y + g|}
  have hm : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have he : chance t g = ∫ y in s, Linear.box y := by
    rw [chance, ← integral_indicator hm]
    simp [s, flag, Set.indicator, ite_mul]
  have hb : ∫ y, Linear.box y = 1 := by simpa using Linear.box_one
  have hn (y : ℝ) : 0 ≤ Linear.box y := indicator_nonneg (fun _ _ => by norm_num) y
  rw [he]
  exact ⟨integral_nonneg hn, (setIntegral_le_integral
    (Integrable.of_integral_ne_zero (hb ▸ one_ne_zero)) (Eventually.of_forall hn)).trans_eq hb⟩

theorem chance_eq (t g : ℝ) : chance t g =
    1 - max (min 1 (t-g) - max (-1) (-t-g)) 0 * (1/2) := by
  let S := Icc (max (-1) (-t-g)) (min 1 (t-g))
  have hs (y : ℝ) : flag (t < |y+g|) * Linear.box y =
      Linear.box y - S.indicator (fun _ => (1:ℝ)/2) y := by
    have he : y ∈ S ↔ y ∈ Icc (-1:ℝ) 1 ∧ |y+g| ≤ t := by
      simp only [S, mem_Icc, max_le_iff, le_min_iff, abs_le]
      constructor <;> intro h <;> constructor <;> constructor <;> linarith
    by_cases h : t < |y+g| <;> by_cases hy : y ∈ Icc (-1:ℝ) 1 <;>
      simp [flag, Linear.box, he, h, hy, ← not_lt, Set.indicator]
  have hb : ∫ y, Linear.box y = 1 := by simpa using Linear.box_one
  unfold chance
  simp_rw [hs]
  have hi : Integrable Linear.box := Integrable.of_integral_ne_zero (by rw [hb]; norm_num)
  have hj : Integrable (S.indicator (fun _ => (1:ℝ)/2)) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [integral_sub hi hj, hb, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']

theorem chance_error (t g : ℝ) :
    chance t g ≤ |g|/2 + |t-1| ∧ |chance t g - |g|/2| ≤ |t-1| + (|g|/2)^2 := by
  have h : |chance t g - chance 1 g| ≤ |t-1| := by
    rw [chance_eq, chance_eq]
    have h₁ : |min 1 (t-g) - min 1 (1-g)| ≤ |t-1| := by
      rw [abs_le]; simp only [min_def]; split_ifs <;> constructor <;>
        linarith [le_abs_self (t-1), neg_le_abs (t-1), abs_nonneg (t-1)]
    have h₂ : |max (-1) (-t-g) - max (-1) (-1-g)| ≤ |t-1| := by
      rw [abs_le]; simp only [max_def]; split_ifs <;> constructor <;>
        linarith [le_abs_self (t-1), neg_le_abs (t-1), abs_nonneg (t-1)]
    have hh (a b c d r : ℝ) (ha : |a-c| ≤ r) (hb : |b-d| ≤ r) :
        |1 - max (a-b) 0 * (1/2) - (1 - max (c-d) 0 * (1/2))| ≤ r := by
      rw [abs_le] at *
      simp only [max_def]
      split_ifs <;> constructor <;> linarith
    exact hh _ _ _ _ _ h₁ h₂
  have he : chance 1 g = min 1 (|g|/2) := by
    rw [chance_eq]
    simp only [abs_eq_max_neg, max_def, min_def]
    split_ifs <;> linarith
  refine ⟨by linarith [(abs_le.mp h).2, he.le.trans (min_le_right _ _)], ?_⟩
  refine (abs_sub_le _ (chance 1 g) _).trans (add_le_add h ?_)
  rw [he]
  rcases le_total 1 (|g|/2) with hg|hg
  · rw [min_eq_left hg, abs_of_nonpos (sub_nonpos.mpr hg)]
    nlinarith
  · rw [min_eq_right hg, sub_self, abs_zero]
    exact sq_nonneg _

end Diagonal.Transition.Crossing
