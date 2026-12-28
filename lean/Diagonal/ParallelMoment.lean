-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.ParallelWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Diagonal.Parallel
open PeakProof Affinity OneDim OneDim.Projection

variable {P : Prob} {p : ℕ → Prob}

lemma weak_int (ht : Tendsto p atTop (𝓝 P)) {g : Plane → ℝ}
    (hg : Continuous g) {B : ℝ}
    (hi : ∀ n, Integrable g (M (p n))) (hb : ∀ n, (∫ x, |g x| ∂M (p n)) ≤ B) :
    Integrable g (M P) := by
  let u (k : ℕ) (x : Plane) := min |g x| (k : ℝ)
  have hc (k) : Continuous (u k) := hg.abs.min continuous_const
  have hn (k x) : 0 ≤ u k x := le_min (abs_nonneg _) (by positivity)
  have hh (k x) : |u k x| ≤ (k : ℝ) := by
    rw [abs_of_nonneg (hn _ _)]
    exact min_le_right _ _
  have hu (k) : (∫ x, u k x ∂M P) ≤ B := by
    apply le_of_tendsto (weak ht (hc k) k (hh k))
    exact .of_forall (fun n => (integral_mono_of_nonneg (.of_forall (hn k))
      (hi n).abs (.of_forall (fun x => min_le_left _ _))).trans (hb n))
  have hf := lintegral_liminf_le (μ := M P) (u := atTop) (f := fun k x => ENNReal.ofReal (u k x))
    (fun k => (hc k).measurable.ennreal_ofReal)
  have he (x) : liminf (fun k => ENNReal.ofReal (u k x)) atTop = ‖g x‖ₑ := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g x|)]
      with k hk
    rw [show u k x = |g x| from min_eq_left hk,← Real.norm_eq_abs]
    exact Real.eNorm_eq_ofReal_abs _
  simp_rw [he] at hf
  refine ⟨hg.aestronglyMeasurable,lt_of_le_of_lt (hf.trans ?_) (ENNReal.ofReal_lt_top (r := B))⟩
  apply liminf_le_of_le
  · isBoundedDefault
  intro b h
  obtain ⟨k,hk₀⟩ := h.exists
  apply hk₀.trans
  have hk : Integrable (u k) (M P) :=
    Integrable.of_bound (hc k).aestronglyMeasurable k (.of_forall fun x => by simpa using hh k x)
  rw [← ofReal_integral_eq_lintegral_ofReal hk (.of_forall (hn k))]
  exact ENNReal.ofReal_le_ofReal (hu k)

def clip (k : ℕ) (x : ℝ) := max (-(k:ℝ)) (min x k)
lemma clip_abs (k : ℕ) (x : ℝ) : |clip k x| ≤ k ∧ |clip k x| ≤ |x| ∧
    (k : ℝ) * |x - clip k x| ≤ x^2 := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  unfold clip
  rcases le_total x (-(k : ℝ)) with h|h
  · rw [min_eq_left (by linarith : x ≤ (k:ℝ)), max_eq_left h, abs_neg,abs_of_nonneg hk,
      abs_of_nonpos (by linarith : x ≤ 0),abs_of_nonpos (by linarith : x - -(k:ℝ) ≤ 0)]
    exact ⟨le_rfl,by linarith,by nlinarith [sq_nonneg (x+k)]⟩
  rcases le_total x (k : ℝ) with h'|h'
  · rw [min_eq_left h',max_eq_right h]
    simp [abs_le.mpr ⟨h,h'⟩,sq_nonneg]
  rw [min_eq_right h',max_eq_right (by linarith : -(k:ℝ) ≤ k),abs_of_nonneg hk,
    abs_of_nonneg (hk.trans h'), abs_of_nonneg (sub_nonneg.mpr h')]
  exact ⟨le_rfl,h',by nlinarith [sq_nonneg (x-k)]⟩

/-- A constant moment passes to the weak limit when the square of
the integrand has uniformly bounded integral. -/
lemma weak_moment (ht : Tendsto p atTop (𝓝 P)) {g : Plane → ℝ}
    (hg : Continuous g) {B a : ℝ} (hi : ∀ n, Integrable g (M (p n)))
    (hi' : ∀ n, Integrable (fun x => g x ^ 2) (M (p n)))
    (hb : ∀ n, (∫ x, g x ^ 2 ∂M (p n)) ≤ B)
    (ha : ∀ n, (∫ x, g x ∂M (p n)) = a) :
    Integrable g (M P) ∧ (∫ x, g x ∂M P) = a := by
  have hgi := weak_int ht hg (B := 1+B) hi (by
    intro n
    have hs := integral_mono (hi n).abs
      ((integrable_const (μ := M (p n)) (1:ℝ)).add (hi' n)) (by
        intro x; simp only [Pi.add_apply]; nlinarith [sq_abs (g x), sq_nonneg (|g x|-1)])
    simp only [Pi.add_apply] at hs
    rw [integral_add (integrable_const _) (hi' n)] at hs
    simpa using hs.trans (add_le_add le_rfl (hb n)))
  refine ⟨hgi,?_⟩
  let u (k : ℕ) (x : Plane) := clip k (g x)
  have hc (k) : Continuous (u k) := by unfold u clip; fun_prop
  have hh (k x) : |u k x| ≤ k := (clip_abs _ _).1
  have hiu (k) (Q : Prob) : Integrable (u k) (M Q) :=
    Integrable.of_bound (hc k).aestronglyMeasurable k (.of_forall fun x => by simpa using hh k x)
  have he (k : ℕ) : (k:ℝ) * |a - ∫ x, u k x ∂M P| ≤ B := by
    apply le_of_tendsto (((weak ht (hc k) k (hh k)).const_sub a).abs.const_mul (k : ℝ))
    apply Eventually.of_forall
    intro n
    rw [← ha n,← integral_sub (hi n) (hiu k (p n))]
    refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)).trans ?_
    rw [← integral_const_mul]
    exact (integral_mono (((hi n).sub' (hiu k (p n))).abs.const_mul k) (hi' n)
      (fun x => (clip_abs _ _).2.2)).trans (hb n)
  have ht' : Tendsto (fun k => ∫ x, u k x ∂M P) atTop (𝓝 (∫ x, g x ∂M P)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (fun k => (hc k).aestronglyMeasurable) hgi.abs
    · exact fun k => .of_forall (fun x => by rw [Real.norm_eq_abs]; exact (clip_abs _ _).2.1)
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g x|)]
      with k hk
    rw [abs_le] at hk
    simp [u,clip,min_eq_left hk.2,max_eq_right hk.1]
  by_contra hn
  have hpos := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have H := ((ht'.const_sub a).abs.eventually (lt_mem_nhds (half_lt_self hpos)))
  obtain ⟨k,hk,hk'⟩ := (H.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (B / (|a - ∫ x, g x ∂M P| / 2))))).exists
  exact (not_lt_of_ge (he k)) (((div_lt_iff₀ (half_pos hpos)).mp hk').trans_le
    (mul_le_mul_of_nonneg_left (le_of_lt hk) (by positivity)))

end Diagonal.Parallel
