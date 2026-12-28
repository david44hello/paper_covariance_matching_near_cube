-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearTail
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Deduction of the two inequalities, with constants uniform in n.
The only small parameters chosen here are functions of the input constants. -/

structure Choice (δ : ℝ) (f : Density n) (t : ℝ) (v : V n) : Prop where
  centered : Centered (excess f (tilt t v))
  mass_lb : Z f ≤ mass (excess f (tilt t v))
  few : inactive f (tilt t v) ≤ δ
  tight : mass (excess f (tilt t v)) = Z f ∨ inactive f (tilt t v) = δ

/-- The one-sided minimization and choice of an active constraint in §7. -/
def Selection (ρ : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → δ < 1/100000000 →
  ∃ D τ : ℝ, 0 < D ∧ 0 < τ ∧
    ∀ {n : ℕ} [NeZero n] {f : Density n}, IsLaw f → OnCube f → Pair f ρ →
      0 < Z f → Z f ≤ τ →
      ∃ (t : ℝ) (v : V n), Choice δ f t v ∧ t^2 + dot v v ≤ D * Z f

def correctionC (K H δ B : ℝ) :=
  let L := 2 + (24*K + 2)*B
  let D := (4*H + 1)*L
  2 * (1 + tailC δ * D + D + B) + 3 * (slopeC K H * L + B)

variable {K H E δ B ρ : ℝ} {f : Density n} {t : ℝ} {v : V n} {h : ℝ → ℝ}

lemma correction_nonneg (hK : 1 ≤ K) (hH : 0 < H) (hδ : 0 < δ) (hB : 0 ≤ B) :
    0 ≤ correctionC K H δ B := by
  have hK' : 0 < K := by linarith
  unfold correctionC tailC slopeC
  dsimp
  positivity

theorem small_linear [NeZero n]
    (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K) (hpr : Prekopa)
    (hi : Hellinger (1/2) H) (hH : 0 < H) (hf : IsLaw f) (hc : OnCube f) (hz : 0 < Z f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ2 : δ ≤ tolerance K H)
    (ch : Choice δ f t v) (he : 0 ≤ E) (hE : E ≤ tolerance K H) (he' : E ≤ (δ/2)^2)
    (hb : E ≤ B * Z f) (hd : deviation (factor t v) ≤ E) (hp : cost (tilt t v) ≤ E)
    (hr : square (remainder t v) ≤ E^2) :
    linearError f ≤ correctionC K H δ B * Z f := by
  let p := tilt t v
  have hn : 0 ≤ p := tilt_nonneg t v
  have hm : Measurable p := tilt_meas t v
  have hg : Good p := tilt_good hd hE
  have hw := hz.trans_le ch.mass_lb
  have hw' := excess_score hs hK hf hc hw ch.centered
  have sl : ∀ s ∈ Ioc (0:ℝ) 1, SmallSlice K H E (omission f p s) p (level f p s) := by
    intro s hss
    apply slices hK hH hf hss.1 hd hp hE
    exact (omit_mono hf hn hm hss.2).trans
      ((inactive_omit hf hm).trans (ch.few.trans hδ2))
  let L := 2 + (24*K + 2)*B
  have hL : 2 * Z f + (24 * K + 2) * E ≤ L * Z f := by
    unfold L
    linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 24*K+2)]
  have hL' : 0 ≤ L * Z f :=
    (add_nonneg (by positivity) (mul_nonneg (by linarith) he)).trans hL
  have hD : mass (excess p f) ≤ (4*H+1) * (L * Z f) := by
    obtain ⟨hi', h⟩ := layers_mass hf hn hm hg.int
    rw [loss_eq hf hg.int, ← h]
    refine (charge_integral hf hc hg hn hm hw' ht hs hK hi hH sl hi'
      (by positivity : 0 ≤ 4*H+1) ?_).trans (mul_le_mul_of_nonneg_left hL (by positivity))
    intro s hss
    exact (sl s hss).mass_loss hi hH ((sl s hss).part.nonneg hs hK) he
  have hP : ∀ u : V n, dot u u = 1 → |proj u p - proj u f| ≤ slopeC K H * (L * Z f) := by
    intro u hu
    obtain ⟨hi', h⟩ := layers_proj hf hc hn hm hg.int hg.support ch.centered u
    rw [← h]
    apply abs_integral_le_integral_abs.trans
    refine (charge_integral hf hc hg hn hm hw' ht hs hK hi hH sl hi'.abs
      (slope_pos hK hH).le ?_).trans (mul_le_mul_of_nonneg_left hL (slope_pos hK hH).le)
    exact fun s hss => (sl s hss).project ht hs hK hi hH hu
  have hT : 0 ≤ tailC δ := by unfold tailC; positivity
  have hW : mass (excess f p) ≤ Z f + tailC δ * ((4*H+1) * (L * Z f)) := by
    rcases ch.tight with heq | heq
    · exact heq.le.trans (le_add_of_nonneg_right
        (mul_nonneg hT (mul_nonneg (by positivity) hL')))
    · exact (positive_error hpr hf hc hg hw hδ hδ1 heq (hd.trans he')).trans
        ((mul_le_mul_of_nonneg_left hD hT).trans (le_add_of_nonneg_left hz.le))
  have hfit := fit hf he hr
  have hm' := slope_bound he hr (mul_nonneg (slope_pos hK hH).le hL') hP
  apply (shift hf v).trans
  apply (add_le_add hfit hm').trans
  unfold correctionC
  dsimp only
  unfold p L at *
  linarith only [hW, hD, hb]

lemma zero_J (hf : IsLaw f) (hj : J f ≤ 0) : f =ᵐ[volume] cube n := by
  have he : J f = 0 := hj.antisymm (integral_nonneg fun x => sq_nonneg _)
  have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (J_int hf)).mp he
  filter_upwards [hh] with x hx
  change (Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2 = 0 at hx
  have h := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  rw [← Real.sq_sqrt (hf.nonneg x), h, Real.sq_sqrt ((cube_isLaw n).nonneg x)]

lemma zero_linear [NeZero n] (hi : Hellinger ρ H) (hf : IsLaw f)
    (hc : OnCube f) (hp : Pair f ρ) (hz : Z f = 0) :
    linearError f = 0 := by
  have he := zero_J hf ((hi hf hc hp).trans (by rw [hz, mul_zero]))
  have hm : mean f = 0 := by
    ext i
    rw [Pi.zero_apply, ← cube_first i]
    exact integral_congr_ae (he.mono fun x hx => by simp [hx])
  rw [centered_linearError hm]
  have h : tv f (cube n) = 0 := by
    unfold tv
    have he' : (fun x => |f x - cube n x|) =ᵐ[volume] (fun _ => (0:ℝ)) :=
      he.mono fun x hx => by simp [hx]
    rw [integral_congr_ae he']
    simp
  simp [h]

lemma large_linear (hs : Scalar K) (hf : IsLaw f) (hc : OnCube f)
    {τ : ℝ} (hτ : 0 < τ) (hz : τ ≤ Z f) :
    linearError f ≤ (5/τ + 3*K) * Z f := by
  have h := (abs_le.mp (linear_L1 hf)).2
  have hu := tv_le_one hf (cube_isLaw n)
  have hm : meanNorm f ≤ 1 + K * Z f := by
    nlinarith [hs hf hc, sq_nonneg (meanNorm f - 1)]
  have ht : 5 ≤ 5/τ * Z f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    linarith
  linarith


/-- Uniform in dimension. The radius for the small-deficit argument is fixed
before choosing f. Theorem 1.3 is used at ρ and at the absolute threshold 1/2. -/
theorem uniform_bound {A : ℝ} (hA : 0 < A) (hprod : ProductEstimate A)
    (ht : Tests K h) (hs : Scalar K) (hK : 1 ≤ K) (hpr : Prekopa)
    (hi : Hellinger (1/2) H) (hH : 0 < H) {R : ℝ} (hiρ : Hellinger ρ R)
    (hsel : Selection ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] (f : Density n), IsLaw f → OnCube f →
      Pair f ρ → linearError f ≤ C * Z f ∧
        tv f (cube n) ≤ C * (Z f + meanNorm f) := by
  let δ := min (1/200000000) (tolerance K H)
  have hδ : 0 < δ := lt_min (by norm_num) (tol_pos hK hH)
  have hδ1 : δ < 1/100000000 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ tolerance K H := min_le_right _ _
  obtain ⟨D, τ, hD, hτ, h⟩ := hsel δ hδ hδ1
  let B := A * D
  have hB : 0 < B := by unfold B; positivity
  let ε := min τ (min (1/D) (min (tolerance K H / B) ((δ/2)^2 / B)))
  have hε : 0 < ε := by have := tol_pos hK hH; unfold ε; positivity
  let C := max 3 (max (correctionC K H δ B) (5/ε + 3*K))
  have hC : 3 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro n hn f hf hc hp
  have hz := hs.nonneg hK hf hc
  have hlin : linearError f ≤ C * Z f := by
    rcases hz.eq_or_lt with h0 | hpos
    · rw [zero_linear hiρ hf hc hp h0.symm, ← h0, mul_zero]
    rcases le_total ε (Z f) with hlarge|hsmall
    · exact (large_linear hs hf hc hε hlarge).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hz)
    have hε' := le_min_iff.mp hsmall
    obtain ⟨h1, h2⟩ := le_min_iff.mp hε'.2
    obtain ⟨h3, h4⟩ := le_min_iff.mp h2
    obtain ⟨t, v, ch, he⟩ := h hf hc hp hpos hε'.1
    have he0 : 0 ≤ t^2 + dot v v := by rw [← len_sq]; positivity
    have he1 := he.trans ((le_div_iff₀' hD).mp h1)
    have hb : A * (t^2 + dot v v) ≤ B * Z f := by
      unfold B
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he hA.le
    obtain ⟨hd, hcost, hr⟩ := hprod.local_bound t v he1
    exact (small_linear ht hs hK hpr hi hH hf hc hpos hδ (by linarith) hδ2 ch
      (mul_nonneg hA.le he0) (hb.trans ((le_div_iff₀' hB).mp h3))
      (hb.trans ((le_div_iff₀' hB).mp h4)) hb hd hcost hr).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hz)
  refine ⟨hlin, ?_⟩
  have hmean : 0 ≤ meanNorm f := Real.sqrt_nonneg _
  have hv := (abs_le.mp (linear_L1 hf)).1
  linarith [mul_le_mul_of_nonneg_right hC hmean, mul_nonneg (by linarith : 0 ≤ C) hz]


end Linear
end Diagonal
