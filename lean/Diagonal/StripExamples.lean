-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.StripTV
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof

/-- The square minus opposite open corner triangles with legs 2a, 2b. -/
def oblique (p t : ℝ) : Set (V 2) :=
  band 0 1 false (1-radius p+t) ((1-radius p)^2 / (1-radius p+t))

variable {p t a b : ℝ}

structure Tilt (p t a b : ℝ) : Prop where
  hp : 0 < p
  hp' : p < 1
  hr : 0 < radius p
  hr' : radius p ≤ 1/16
  ht : 0 < t
  ht' : t ≤ radius p/8
  ha : 0 < a
  ha' : a < 1
  hb : 0 < b
  hb' : b < 1
  he : a = 1-radius p+t
  hbl : 1-radius p-t ≤ b
  hbu : b ≤ 1-radius p
  hab : a*b = (1-radius p)^2
  hvol : 1-a*b = p

lemma tilt_facts (hp : 0 < p) (hp' : p ≤ 1/16) (ht : 0 < t) (ht' : t ≤ radius p/8) :
    Tilt p t (1-radius p+t) ((1-radius p)^2 / (1-radius p+t)) := by
  obtain ⟨hr,hr',hrp⟩ := radius_facts hp (by linarith)
  have h1 : radius p ≤ 1/16 := by nlinarith
  have ha : 0 < 1-radius p+t := by linarith
  have hb : (1-radius p)^2 / (1-radius p+t) ≤ 1-radius p := by
    rw [div_le_iff₀ ha]; nlinarith
  have he : (1-radius p+t) * ((1-radius p)^2 / (1-radius p+t)) = (1-radius p)^2 := by
    field_simp
  refine ⟨hp, by linarith, hr, h1, ht, ht', ha, by linarith,
    div_pos (sq_pos_of_pos (by linarith)) ha, by linarith, rfl, ?_, hb, he, ?_⟩
  · rw [le_div_iff₀ ha]; nlinarith
  · rw [he]; nlinarith


abbrev B (a b : ℝ) : Set (V 2) := band 0 1 false a b

lemma Tilt.body (h : Tilt p t a b) : SymmetricBody (B a b) :=
  band_symm 0 1 false h.ha h.ha' h.hb h.hb'

lemma Tilt.volume_eq (h : Tilt p t a b) : volume.real (B a b) = p * 2^2 := by
  rw [B, band_volume (n := 0) (by decide) false h.ha h.ha' h.hb h.hb', h.hvol]

lemma Tilt.excess (h : Tilt p t a b) :
    p * Z (uniform (B a b)) ≤ 4 * radius p^2 * (1-radius p)^2 + 4*t^2 := by
  have hz := band_Z (n := 0) (i := 0) (j := 1) (by decide) false h.ha h.ha' h.hb h.hb'
  rw [h.hvol] at hz
  have he : (1-a)^2+(1-b)^2 ≤ 2*(radius p)^2 + 2*t^2 := by
    rw [h.he]
    nlinarith [h.hbl, h.hbu, h.ht, h.hr]
  rw [B, hz, mul_assoc 2 a b]
  have hp := h.hp
  have hu := mul_le_mul_of_nonneg_left he (by nlinarith [h.ha,h.hb] : 0 ≤ 2*(a*b))
  nlinarith only [hu, h.hab, congrArg (fun u => u * (radius p)^2) h.hab,
    mul_le_mul_of_nonneg_right (show a*b ≤ 1 by linarith [h.hvol]) (sq_nonneg t)]


lemma Tilt.window_out (h : Tilt p t a b) (s : Bool) :
    window (radius p) t s ⊆ strip p 0 1 s \ B a b := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hx.1
  obtain ⟨hy₁, hy₂⟩ := hx.2
  have hw : width a b ≤ 2*a*radius p := by
    unfold width
    nlinarith [h.he, h.hbl, mul_nonneg (sub_nonneg.mpr h.ha'.le)
      (sub_nonneg.mpr h.hbu)]
  have hd : t ≤ a-b := by linarith [h.he,h.hbu]
  refine ⟨⟨window_box h.hr h.hr' h.ht' s hx, ?_⟩, ?_⟩
  · change |x 0 + orient s (x 1)| ≤ 2*radius p
    rw [abs_le]
    constructor <;> linarith [h.ht',h.hr]
  · intro hmem
    have H : |b*x 0 + a * -x 1| ≤ width a b := hmem.2
    rw [abs_le] at H
    cases s
    · simp [orient] at hy₁
      nlinarith only [H.1, hw, h.ht, mul_le_mul_of_nonneg_left hy₁ h.ha.le,
        mul_le_mul_of_nonneg_right h.ha'.le h.ht.le,
        mul_le_mul_of_nonneg_left hx₁ (show 0 ≤ a-b by linarith [h.ht]), hd]
    · simp [orient] at hy₁
      nlinarith only [H.2, hw, h.ht, h.ht', h.hr', h.hr,
        mul_le_mul_of_nonneg_left hy₁ h.ha.le, mul_le_mul_of_nonneg_left hx₁ h.hb.le,
        mul_le_mul_of_nonneg_left hx₁ h.ha.le,
        mul_le_mul_of_nonneg_left h.ht' h.ha.le, h.ha, h.hb,
        mul_le_mul_of_nonneg_left h.hr' h.ha.le]


lemma Tilt.tv_lower (h : Tilt p t a b) (s : Bool) :
    t / 128 ≤ p * tv (uniform (B a b)) (uniform (strip p 0 1 s)) := by
  have hd := strip_body h.hp h.hp' (0 : Fin 2) 1 s
  have hv := (model h.hp h.hp' (show (0 : Fin 2) ≠ 1 by decide) s).1
  have he := overlap h.body.1 hd h.volume_eq hv
  have hm := measureReal_mono (μ := volume) (h.window_out s)
    (measure_ne_top_of_subset sdiff_subset hd.1.measure_lt_top.ne)
  rw [window_volume h.hr h.hr' h.ht h.ht' s] at hm
  linarith [measureReal_inter_add_sdiff (μ := volume) h.body.1.1.measurableSet hd.1.measure_lt_top.ne]

lemma Tilt.dd_lower (h : Tilt p t a b) :
    t / 128 ≤ p * deltaDist (uniform (B a b)) p := by
  have : Nonempty (Index 2) := idx_nonempty le_rfl
  rw [← div_le_iff₀' h.hp]
  apply le_ciInf
  rintro ⟨⟨i,j,s⟩, hij⟩
  change i ≠ j at hij
  change _ ≤ tv _ (uniform (strip p i j s))
  have hw : 0 < 1-radius p := by linarith [h.hr']
  rw [div_le_iff₀' h.hp]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h.tv_lower s
  · rw [← band_is_strip _ _ s hw rfl, band_swap, band_is_strip _ _ s hw rfl]
    exact h.tv_lower s
  · exact (hij rfl).elim


lemma Tilt.core (h : Tilt p t a b) :
    B a a ⊆ strip p 0 1 false ∩ B a b := by
  intro x hx
  have H : |a * x 0 + a * -x 1| ≤ width a a := hx.2
  rw [← mul_add, abs_mul, abs_of_pos h.ha] at H
  have hsum : |x 0 + -x 1| ≤ 2*(1-a) := by
    apply (mul_le_mul_iff_right₀ h.ha).mp
    unfold width at H
    linarith
  have hdiff : 0 ≤ a-b := by linarith [h.he,h.hbu,h.ht]
  refine ⟨⟨hx.1, ?_⟩, hx.1, ?_⟩
  · change |x 0 + -x 1| ≤ 2*radius p
    linarith [h.ht,h.he]
  · change |b*x 0 + a * -x 1| ≤ width a b
    calc
      _ = |b * (x 0 + -x 1) + (a-b) * -x 1| := by congr 1; ring
      _ ≤ |b * (x 0 + -x 1)| + |(a-b) * -x 1| := abs_add_le _ _
      _ ≤ b * (2*(1-a)) + (a-b) * 1 := by
        rw [abs_mul, abs_mul, abs_of_pos h.hb, abs_of_nonneg hdiff, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum h.hb.le)
          (mul_le_mul_of_nonneg_left (hx.1 1) hdiff)
      _ = width a b := by unfold width; ring

lemma Tilt.dd_upper (h : Tilt p t a b) :
    p * deltaDist (uniform (B a b)) p ≤ 2*t := by
  have hd := strip_body h.hp h.hp' (0 : Fin 2) 1 false
  have hv := (model h.hp h.hp' (show (0 : Fin 2) ≠ 1 by decide) false).1
  have he := overlap h.body.1 hd h.volume_eq hv
  have hm := measureReal_mono (μ := volume) h.core
    (measure_ne_top_of_subset inter_subset_left hd.1.measure_lt_top.ne)
  rw [B, band_volume (n := 0) (by decide) false h.ha h.ha' h.ha h.ha'] at hm
  have hl : deltaDist (uniform (B a b)) p ≤
      tv (uniform (B a b)) (uniform (strip p 0 1 false)) :=
    ciInf_le (f := fun u : Index 2 =>
      tv (uniform (B a b)) (uniform (strip p u.val.1 u.val.2.1 u.val.2.2)))
      ⟨0, by rintro _ ⟨u,rfl⟩; exact tv_nonneg _ _⟩ ⟨(0,1,false), by decide⟩
  apply (mul_le_mul_of_nonneg_left hl h.hp.le).trans
  have hu : a*a - (1-radius p)^2 ≤ 2*t := by
    rw [h.he]; nlinarith [h.ht,h.ht',h.hr]
  change (1-a*a)*2^2 ≤ volume.real (strip p 0 1 false ∩ B a b) at hm
  linarith [h.hvol, h.hab]

end StripProof
end Diagonal
