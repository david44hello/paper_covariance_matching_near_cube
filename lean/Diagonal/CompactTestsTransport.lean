-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.CompactTestsCDF
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.CompactTests


abbrev core : Set ℝ := Icc (1/8) (7/8)

theorem core_sub : core ⊆ Ioo (0:ℝ) 1 :=
  fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem core_bound (a : Path) {s : ℝ} (hs : s ∈ core) : |a.q s| ≤ 13/16 := by
  have h := abs_le.mp (a.flat s hs).1
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2]

theorem covers (a b : Path) :
    Icc (-(9/16):ℝ) (9/16) ⊆ segment a b '' core := by
  have h1 : (1/8:ℝ) ∈ core := ⟨le_rfl,by norm_num⟩
  have h2 : (7/8:ℝ) ∈ core := ⟨by norm_num,le_rfl⟩
  have h := ((segment_cont a b).mono (core_sub.trans Ioo_subset_Icc_self)).surjOn_Icc h1 h2
  apply Subset.trans _ h
  refine Icc_subset_Icc ?_ ?_
  · unfold segment
    linarith [(abs_le.mp (a.flat _ h1).1).2,(abs_le.mp (b.flat _ h1).1).2]
  · unfold segment
    linarith [(abs_le.mp (a.flat _ h2).1).1,(abs_le.mp (b.flat _ h2).1).1]

theorem pullback {g : ℝ → ℝ}
    (hc : Continuous g) (a b : Path) (hn : ∀ s ∈ core, 0 ≤ g (segment a b s))
    {e : ℝ → ℝ} (he : IntegrableOn e (Ioo 0 1))
    (h : ∀ s ∈ core, g (segment a b s) ≤ e s) :
    (∫ x in Icc (-(9/16):ℝ) (9/16), g x) ≤ 4 * ∫ s in core, e s := by
  have him : IsCompact (segment a b '' core) :=
    isCompact_Icc.image_of_continuousOn
      ((segment_cont _ _).mono (core_sub.trans Ioo_subset_Icc_self))
  have hg := hc.continuousOn.integrableOn_compact (μ := volume) him
  have hder : ∀ x ∈ core, HasDerivWithinAt (segment a b) (speed a b x) core x :=
    fun x hx => (segment_deriv a b x (core_sub hx)).hasDerivWithinAt
  have hinj := (segment_mono a b).injOn.mono (core_sub.trans Ioo_subset_Icc_self)
  have hme : MeasurableSet core := measurableSet_Icc
  have hnn : ∀ᵐ x ∂volume.restrict (segment a b '' core), 0 ≤ g x := by
    filter_upwards [ae_restrict_mem him.measurableSet] with x hx
    obtain ⟨s,hs,rfl⟩ := hx
    exact hn s hs
  refine (setIntegral_mono_set hg hnn (Eventually.of_forall (covers a b))).trans ?_
  rw [integral_image_eq_integral_abs_deriv_smul hme hder hinj, ← integral_const_mul]
  refine setIntegral_mono_on
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul hme hder hinj g).mp hg)
    (Integrable.const_mul (he.mono_set core_sub) 4) hme ?_
  intro s hs
  rw [smul_eq_mul,abs_of_pos (speed_pos a b s (core_sub hs))]
  exact mul_le_mul (by unfold speed; linarith [(a.flat _ hs).2,(b.flat _ hs).2])
    (h _ hs) (hn _ hs) (by norm_num)

/-- The mass of the middle slice is relative to the geometric mean of
the two endpoint masses. The final identity is the log-density convention,
restricted to the box where V is represented continuously. -/
structure Chord (V : ℝ → ℝ → ℝ) (δ β : ℝ) where
  t : ℝ
  lo : 5/8 < t
  hi : t < 3/4
  a : Slice
  b : Slice
  drift : (a.mean - b.mean)^2 ≤ β
  m : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ m x
  int : Integrable m
  mass : (∫ x, m x) ≤ 1 + δ
  mid : ∀ u ∈ Ioo a.l a.r, ∀ v ∈ Ioo b.l b.r,
    Real.sqrt (a.p u * b.p v) ≤ m ((u+v)/2)
  logratio : ∀ u ∈ Ioo a.l a.r, ∀ v ∈ Ioo b.l b.r, |u| ≤ 13/16 → |v| ≤ 13/16 →
    Real.log (m ((u+v)/2) / Real.sqrt (a.p u * b.p v)) =
      (V t u + V (-t) v)/2 - V 0 ((u+v)/2)

namespace Chord
variable {V : ℝ → ℝ → ℝ} {δ β : ℝ} (c : Chord V δ β)

def y := segment c.a.path c.b.path
def r := speed c.a.path c.b.path
def excess (s : ℝ) := |c.r s| * c.m (c.y s) - 1
def deficit (s : ℝ) := (V c.t (c.a.q s) + V (-c.t) (c.b.q s))/2 - V 0 (c.y s)

theorem integral :
    IntegrableOn c.excess (Ioo 0 1) ∧ (∫ s in Ioo (0:ℝ) 1, c.excess s) ≤ δ := by
  have hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivWithinAt c.y (c.r s) (Ioo 0 1) s :=
    fun s hs => (segment_deriv _ _ s hs).hasDerivWithinAt
  have hm : InjOn c.y (Ioo (0:ℝ) 1) := (segment_mono _ _).injOn.mono Ioo_subset_Icc_self
  have hi : IntegrableOn (fun s => |c.r s| * c.m (c.y s)) (Ioo 0 1) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hm c.m).mp
      c.int.integrableOn
  have he := (setIntegral_le_integral (s := c.y '' Ioo 0 1) c.int
    (Eventually.of_forall c.nonneg)).trans c.mass
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm] at he
  simp only [smul_eq_mul] at he
  refine ⟨hi.sub (int_const 1),?_⟩
  unfold excess
  rw [integral_sub hi (int_const 1),integral_one]
  linarith

def D (s : ℝ) := Real.log (c.m (c.y s) / Real.sqrt (c.a.p (c.a.q s) * c.b.p (c.b.q s)))

theorem compare {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ c.D s ∧ c.D s + (weight s * |c.a.v s - c.b.v s|)^2/32 ≤ c.excess s := by
  let P := c.a.p (c.a.q s) * c.b.p (c.b.q s)
  have hp : 0 < P := mul_pos (c.a.pos _ (c.a.q_mem hs)) (c.b.pos _ (c.b.q_mem hs))
  have hg := Real.sqrt_pos.mpr hp
  have h1 : 1 ≤ c.m (c.y s) / Real.sqrt P :=
    (one_le_div hg).mpr (c.mid _ (c.a.q_mem hs) _ (c.b.q_mem hs))
  have hd : 0 ≤ c.D s := Real.log_nonneg h1
  have he : Real.exp (c.D s) = c.m (c.y s) / Real.sqrt P :=
    Real.exp_log (zero_lt_one.trans_le h1)
  have h := gap (c.a.v_pos hs) (c.b.v_pos hs) (weight_nonneg hs)
    (c.a.tail hs) (c.b.tail hs) hd
  have hsq : Real.sqrt (c.a.v s * c.b.v s) = (Real.sqrt P)⁻¹ := by
    rw [Slice.v,Slice.v,← mul_inv,Real.sqrt_inv]
  rw [he,hsq,div_inv_eq_mul] at h
  refine ⟨hd,h.trans_eq ?_⟩
  have hr : 0 < c.r s := speed_pos _ _ _ hs
  rw [excess,abs_of_pos hr, show c.r s = (c.a.v s + c.b.v s)/2 from rfl]
  field_simp

theorem nonnegative {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ c.excess s :=
  (add_nonneg (c.compare hs).1 (by positivity)).trans (c.compare hs).2

theorem core_gap {s : ℝ} (hs : s ∈ core) : 0 ≤ c.deficit s ∧ c.deficit s ≤ c.excess s := by
  have h := c.compare (core_sub hs)
  have he : c.D s = c.deficit s :=
    c.logratio _ (c.a.q_mem (core_sub hs)) _ (c.b.q_mem (core_sub hs))
      (core_bound c.a.path hs) (core_bound c.b.path hs)
  rw [← he]
  exact ⟨h.1,(le_add_of_nonneg_right (by positivity)).trans h.2⟩

theorem separation {s : ℝ} (hs : s ∈ core) : (c.a.q s - c.b.q s)^2 ≤ 4096*δ + 2*β := by
  have h := variation c.a.path c.b.path c.integral.1 (fun r hr =>
    (le_add_of_nonneg_left (c.compare hr).1).trans (c.compare hr).2) hs
  simp only [Slice.path,Slice.q_mean] at h
  linarith only [h,c.integral.2,c.drift,sq_nonneg
    (c.a.q s - c.b.q s - 2*(c.a.mean - c.b.mean))]

end Chord
end Diagonal.CompactTests

