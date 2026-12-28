-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchQuadratic
public import Diagonal.MatchFibers
public import Diagonal.MatchMean
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

variable {p : Params} {f : Density n} {R : ℝ}

theorem one_le_root (hn : 1 ≤ n) : 1 ≤ Real.sqrt n := by
  simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)

theorem ge_distance (hn : 1 ≤ n) (hf : IsLaw f) :
    d f ≤ Real.sqrt n * loss n (d f) := by
  have he := loss_ge hn (d_nonnegative f) (d_le_one hf)
  exact he.trans (le_mul_of_one_le_left ((d_nonnegative f).trans he) (one_le_root hn))

theorem small_reference (hs : p.Slices) (ho : p.Omitted) (hg : LiftGeometry)
    (hR : 0 < R) (hr : RowEstimate R) (hn : 1 ≤ n)
    (hf : IsLaw f) (hc : Centered f) (hd : d f < p.D) :
    dc f ≤ (1 + R * p.localC) * (Real.sqrt n * loss n (d f)) := by
  have he : dc f ≤ d f + R * (Real.sqrt n * (p.localC * loss n (d f))) := by
    let F := fun x => x + R * (Real.sqrt n * (p.localC * loss n x))
    apply approx_inf (F := F) (continuous_id.add (continuous_const.mul
      (continuous_const.mul (continuous_const.mul (continuous_loss n))))) hd
    intro A ha
    have h := p.raw_law hs ho hg hn (map_law A.symm hf) (map_centered A.symm hf hc)
      ((tv_pull A).trans_lt ha)
    rw [tv_pull] at h
    exact (correct_frame hR hr hn hf A).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) hR.le) _)
  linarith only [he, ge_distance hn hf]

def matchingC (p : Params) (R : ℝ) := 1 + R * p.localC + p.D⁻¹

theorem matchingC_one (p : Params) (hR : 0 < R) : 1 ≤ matchingC p R := by
  have h := p.localC_pos
  have h' := p.posD
  unfold matchingC
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem match_loss (hs : p.Slices) (ho : p.Omitted) (hg : LiftGeometry) (hR : 0 < R)
    (hr : RowEstimate R) (hn : 1 ≤ n) (hf : IsLaw f) (hc : Centered f) :
    dc f ≤ matchingC p R * min 1 (Real.sqrt n * loss n (d f)) := by
  have hD := p.posD
  have hC := p.localC_pos
  have h1 := matchingC_one p hR
  have h0 : 0 ≤ matchingC p R := by linarith
  have hd := ge_distance hn hf
  have hx := (d_nonnegative _).trans hd
  rw [mul_min_of_nonneg _ _ h0, mul_one]
  refine le_min ((dc_le_one hf).trans h1) ?_
  rcases lt_or_ge (d f) p.D with h|h
  · exact (small_reference hs ho hg hR hr hn hf hc h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr hD.le)) hx)
  refine (dc_le_one hf).trans ?_
  calc
    1 = p.D⁻¹ * p.D := (inv_mul_cancel₀ hD.ne').symm
    _ ≤ matchingC p R * _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
      (h.trans hd) hD.le h0

open Asymptotics in
theorem escape_limit (hs : p.Slices) (ho : p.Omitted) (hg : LiftGeometry)
    (hR : 0 < R) (hr : RowEstimate R)
    {u : ∀ k, Density k} (hu : ∀ᶠ k in atTop, IsLaw (u k) ∧ Centered (u k))
    (hd : (fun k => d (u k)) =o[atTop]
      (fun k : ℕ => 1 / (Real.sqrt k * Real.log k))) :
    Tendsto (fun k => ec (u k)) atTop (𝓝 0) := by
  have ht := (small_scale hd (hu.mono fun k hk =>
    ⟨d_nonnegative _, d_le_one hk.1⟩)).const_mul (matchingC p R)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hu.mono fun _ hk => ec_nonnegative hk.1) ?_
  filter_upwards [hu, eventually_ge_atTop 1] with k hk hk'
  exact (ec_le_dc hk.1).trans ((match_loss hs ho hg hR hr hk' hk.1 hk.2).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans (matchingC_one p hR))))

theorem loss_log {x : ℝ} (n : ℕ) (hx : 0 ≤ x) :
    loss n x = x * min (n : ℝ) (Real.log (Real.exp 1 / x)) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, loss]
  rw [loss_eq n hx, Real.log_div (Real.exp_pos _).ne' h.ne', Real.log_exp]

open Asymptotics in
/-- Theorem 11.1, including the continuous value at zero and the limit of
the infimum of escape probabilities along varying dimensions. -/
theorem theorem11_1 (hs : p.Slices) (hQ : CubeMoment p.C) :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    (∀ u : ∀ k, Density k, (∀ᶠ k in atTop, IsLaw (u k) ∧ Centered (u k)) →
      ((fun k => d (u k)) =o[atTop] (fun k : ℕ => 1 / (Real.sqrt k * Real.log k))) →
      Tendsto (fun k => ec (u k)) atTop (𝓝 0)) := by
  let R : ℝ := 4
  have hR : 0 < R := by norm_num [R]
  have hr : RowEstimate R := row_estimate
  have ho : p.Omitted := omitted_from_moment hQ
  have hg : LiftGeometry := Potential.geometry
  refine ⟨⟨matchingC p R, lt_of_lt_of_le zero_lt_one (matchingC_one p hR), ?_⟩,
    fun _ hu hd => escape_limit hs ho hg hR hr hu hd⟩
  intro m hm g hf hc
  have h := match_loss hs ho hg hR hr hm hf hc
  rw [loss_log _ (d_nonnegative _), ← mul_assoc] at h
  refine ⟨d_le_dc hf, h, fun h0 => le_antisymm ?_ (h0 ▸ d_le_dc hf)⟩
  simpa [h0] using h

/-- The two upper estimates from Theorem 1.5 used in §12. -/
def EscapeBounds : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
      Pair g ρ → escape g < ε →
      tv g (cube m) ≤ C * escape g ∧ G g ≤ C * escape g

/-- The cited even-law inequality of LocalTV, Theorem 1.1. -/
def EvenGapLower (δ L : ℝ) : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → EvenLaw g → d g < δ → d g ≤ L * G g

theorem escape_improved (hs : p.Slices) (ho : p.Sections) (hg : LiftGeometry)
    (he : EscapeBounds) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → Centered g → UnitVar g → Pair g ρ → escape g < ε →
      covError g ≤ C * escape g := by
  obtain ⟨ε, C, hε, hC, hu⟩ := he ρ hρ hρ'
  have ha := p.gapC_pos
  have hb := p.tvC_pos
  refine ⟨min ε (p.D / C), (p.gapC + p.tvC) * C,
    lt_min hε (div_pos p.posD hC), by positivity, ?_⟩
  intro m hm g hf hc hv hp hx
  obtain ⟨ht, hg'⟩ := hu hm hf hc hv hp (hx.trans_le (min_le_left _ _))
  have hd : tv g (cube m) < p.D := ht.trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (hx.trans_le (min_le_right _ _)))
  refine (p.signed_law hs ho hg hf hc hd).trans ?_
  rw [add_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hg' ha.le) (mul_le_mul_of_nonneg_left ht hb.le)

theorem signed_match (hs : p.Slices) (ho : p.Sections) (hg : LiftGeometry)
    (hR : 0 < R) (hr : RowEstimate R) (hn : 1 ≤ n) (hf : IsLaw f) (hc : Centered f)
    (hd : d f < p.D) :
    dc f ≤ d f + R * (Real.sqrt n * (p.gapC * G f + p.tvC * d f)) := by
  let F := fun x => x + R * (Real.sqrt n * (p.gapC * G f + p.tvC * x))
  apply approx_inf (F := F) (by unfold F; fun_prop) hd
  intro A ha
  have h := p.signed_law hs ho hg (map_law A.symm hf) (map_centered A.symm hf hc)
    ((tv_pull A).trans_lt ha)
  rw [tv_pull, gap_frame hf] at h
  exact (correct_frame hR hr hn hf A).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) hR.le) _)

theorem even_match {δ L : ℝ} (hs : p.Slices) (ho : p.Sections) (hg : LiftGeometry)
    (hR : 0 < R) (hr : RowEstimate R) (hL : 0 < L) (hl : EvenGapLower δ L)
    (hn : 1 ≤ n) (hf : IsLaw f) (he : EvenLaw f) (hd : d f < min p.D δ) :
    dc f ≤ (1 + L + R * (p.gapC + p.tvC * L)) * min 1 (Real.sqrt n * G f) := by
  have hdg := hl hn hf he (hd.trans_le (min_le_right _ _))
  have hg0 : 0 ≤ G f := nonneg_of_mul_nonneg_right ((d_nonnegative _).trans hdg) hL
  have hp := p.gapC_pos
  have ht := p.tvC_pos
  have hh := signed_match hs ho hg hR hr hn hf (even_centered he)
    (hd.trans_le (min_le_left _ _))
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((dc_le_one hf).trans (by
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hL.le) (by positivity))) ?_
  have h1 := hdg.trans (le_mul_of_one_le_left (mul_nonneg hL.le hg0) (one_le_root hn))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdg ht.le) (Real.sqrt_nonneg n)) hR.le
  linarith only [hh, h1, h2, mul_nonneg (Real.sqrt_nonneg n) hg0]

/-- Theorem 12.1. The first two conclusions require no symmetry. -/
theorem theorem12_1 {δ L : ℝ} (hs : p.Slices) (hn : NegativeParts p.C)
    (hm : MeanBound p.C)
    (he : EscapeBounds)
    (hδ : 0 < δ) (hL : 0 < L) (hl : EvenGapLower δ L) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) := by
  have hp := p.gapC_pos
  have ht := p.tvC_pos
  have ho : p.Sections := sections_from_mean hn (mean_to_test p.posC.le hm)
  let R : ℝ := 4
  have hR : 0 < R := by norm_num [R]
  have hr : RowEstimate R := row_estimate
  have hg : LiftGeometry := Potential.geometry
  exact ⟨⟨p.D, p.gapC, p.tvC, p.posD, hp, ht,
    fun {_} _ {_} hf hc hx => p.signed_law hs ho hg hf hc hx⟩,
    escape_improved hs ho hg he,
    ⟨min p.D δ, 1 + L + R * (p.gapC + p.tvC * L), lt_min p.posD hδ, by positivity,
      fun {_} hn {_} hf hE hd => even_match hs ho hg hR hr hL hl hn hf hE hd⟩⟩

end Match
end Diagonal

