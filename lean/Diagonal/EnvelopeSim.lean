-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.EnvelopeCaps
public import Diagonal.EnvelopeExact
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

open ProbabilityTheory Matrix

namespace Envelope

open scoped Matrix.Norms.Frobenius
open LogConcaveEntropy278.Affine

variable {n k : ℕ} {b : ℝ} {M : GaussianModel} {B : ∀ n, Blocks n M.k}

def axes (B : Blocks n k) (O : Sq k) : Rect k n := (B.U * O)ᵀ

theorem axes_unit {B : Blocks n k} {O : Sq k} (hb : ∀ j, (B.J j).Nonempty)
    (hO : Oᵀ * O = 1) (j : Fin k) : axes B O j ⬝ᵥ axes B O j = 1 := by
  have he : axes B O * (axes B O)ᵀ = 1 := by
    unfold axes
    rw [transpose_transpose, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Oᵀ,
      Blocks.orthonormal hb, Matrix.mul_one, hO]
  simpa [Matrix.mul_apply, dotProduct] using congrArg (fun A : Sq k => A j j) he

structure Cuts (b : ℝ) (M : GaussianModel) (B : ∀ n, Blocks n M.k) where
  exactB : ExactBlocks M B
  O : Sq M.k
  l : V M.k
  left : O * Oᵀ = 1
  right : Oᵀ * O = 1
  eig : M.C * O = O * diagonal l
  nonneg : ∀ j, 0 ≤ l j
  total : ∑ j, l j = 1
  s : ℕ → V M.k
  levels : ∀ᶠ n in atTop, ∀ j, 0 < s n j ∧ tail (axes (B n) O j) (s n j) = l j * rate b n

theorem make_cuts (hb : 0 < b) (hB : ExactBlocks M B) : Nonempty (Cuts b M B) := by
  obtain ⟨O,l,hl,hr,he,hn,ht⟩ := psd_eigenbasis M.psd
  have ht' := ht.trans M.tr
  let good (n : ℕ) := (∀ i, ((B n).J i).Nonempty) ∧ 0 < rate b n ∧ rate b n < 1
  have hx (n : ℕ) (j : Fin M.k) : ∃ t : ℝ, good n →
      0 < t ∧ tail (axes (B n) O j) t = l j * rate b n := by
    by_cases h : good n
    · have hj : l j ≤ 1 := (Finset.single_le_sum (f := l) (fun i _ => hn i)
        (Finset.mem_univ j)).trans_eq ht'
      obtain ⟨t,ht⟩ := threshold (axes_unit h.1 hr j) (mul_nonneg (hn j) h.2.1.le)
        ((mul_le_of_le_one_left h.2.1.le hj).trans_lt h.2.2)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose s hs using hx
  refine ⟨⟨hB,O,l,hl,hr,he,hn,ht',s,?_⟩⟩
  filter_upwards [eventually_nonempty hB, rate_pos hb,
    (rate_zero b).eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂ h₃
  exact fun j => hs n j ⟨h₁,h₂,h₃⟩

namespace Cuts

variable (X : Cuts b M B)
def K (n : ℕ) := cut (axes (B n) X.O) (X.s n)
def laws : Laws := fun n => uniform (X.K n)
def inflated (L : ℝ) (n : ℕ) :=
  cut (axes (B n) X.O) (fun j => X.s n j + L * rate b n)

theorem bodies : ∀ᶠ n in atTop, SymmetricBody (X.K n) :=
  X.levels.mono fun _ hn => cut_body _ fun i => (hn i).1

theorem uniform_sym : UniformSymmetric X.laws :=
  X.bodies.mono fun n hn => ⟨X.K n, hn, rfl⟩

theorem law_center : ∀ᶠ n in atTop, IsLaw (X.laws n) ∧ Centered (X.laws n) :=
  X.bodies.mono fun _ hn => ⟨hn.1.isLaw,sym_center hn⟩

/-- Overlap of distinct cap pairs and the mass change on enlarging all
thresholds by a fixed multiple of the nominal mass. -/
def TailEstimate : Prop :=
  ∀ L : ℝ, 0 ≤ L → Tendsto
    (fun n => (∫ x in (X.inflated L n)ᶜ, cube n x) / rate b n) atTop (𝓝 1)

/-- Pointwise displacement on the finitely many delocalized cut normals,
after reorienting the columns of a sufficiently close reference. -/
def Displacement : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ A : Frame n,
    tv (X.laws n) (reference A) ≤ tv (X.laws n) (cube n) →
      ∃ P : Frame n, reference P = reference A ∧
        ∀ x ∈ Q n, ∀ j, |axes (B n) X.O j ⬝ᵥ (P x - x)| ≤ L * rate b n

end Cuts

theorem tv_outside {K : Set (V n)} (hK : Body K) {g : Density n} (hg : IsLaw g) :
    (∫ x in Kᶜ, g x) ≤ tv (uniform K) g := by
  rw [tv_overlap hK.isLaw hg, ← hg.mass, ← integral_add_compl hK.1.measurableSet hg.integrable]
  have hle : (∫ x, min (uniform K x) (g x)) ≤ ∫ x in K, g x := by
    rw [← integral_indicator hK.1.measurableSet]
    refine integral_mono (hK.isLaw.integrable.inf hg.integrable)
      (hg.integrable.indicator hK.1.measurableSet) ?_
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact min_le_right _ _
    · simp [uniform,hx,hg.nonneg x]
  linarith

theorem tv_cut {K : Set (V n)} (hK : Body K) (hs : K ⊆ Q n) :
    tv (uniform K) (cube n) = ∫ x in Kᶜ, cube n x := by
  have hmin (x : V n) : min (uniform K x) (cube n x) = K.indicator (cube n) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, min_eq_right]
      rw [cube, uniform, indicator_of_mem (hs hx), uniform, indicator_of_mem hx]
      exact inv_anti₀ hK.volume_pos (measureReal_mono hs (Q_body n).1.measure_lt_top.ne)
    · simp [uniform,hx,(cube_isLaw n).nonneg x]
  rw [tv_overlap hK.isLaw (cube_isLaw n)]
  simp_rw [hmin, integral_indicator hK.1.measurableSet]
  have hi := integral_add_compl hK.1.measurableSet (cube_isLaw n).integrable
  rw [(cube_isLaw n).mass] at hi
  linarith

theorem displaced_outside {K E : Set (V n)} (hK : Body K) (hE : Body E)
    (P : Frame n) (hp : ∀ x ∈ Q n, P x ∈ K → x ∈ E) :
    (∫ x in Eᶜ, cube n x) ≤ tv (uniform K) (reference P) := by
  refine le_trans ?_ (tv_outside hK (reference_isLaw P))
  have hm := hK.1.measurableSet.compl
  have he : (∫ x in Kᶜ, reference P x) =
      ∫ x, Kᶜ.indicator (fun _ => (1 : ℝ)) (P x) * cube n x := by
    rw [reference_transform, ← integral_indicator hm]
    have hh := integral_mul_transform P 0 (cube n) (Kᶜ.indicator (fun _ => (1 : ℝ)))
    simp only [add_zero] at hh
    refine (integral_congr_ae ?_).trans hh
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K <;> simp [hx]
  rw [he, ← integral_indicator hE.1.measurableSet.compl]
  have hi : Integrable (fun x => Kᶜ.indicator (fun _ => (1 : ℝ)) (P x) * cube n x) := by
    have hc := P.toContinuousLinearEquiv.continuous
    have hP : Measurable P := hc.measurable
    have ht : (fun x => Kᶜ.indicator (fun _ => (1 : ℝ)) (P x) * cube n x) =
        (P ⁻¹' Kᶜ).indicator (cube n) := by
      ext x
      by_cases hx : P x ∈ K <;> simp [hx]
    rw [ht]
    exact (cube_isLaw n).integrable.indicator (hm.preimage hP)
  refine integral_mono ((cube_isLaw n).integrable.indicator hE.1.measurableSet.compl) hi ?_
  intro x
  by_cases hx : x ∈ Q n
  · have h := hp x hx
    by_cases hy : P x ∈ K
    · simp [hy,h hy]
    · by_cases hz : x ∈ E <;> simp [hy,hz,(cube_isLaw n).nonneg x]
  · simp [Set.indicator,cube_off_Q x hx]


def identityFrame (n : ℕ) : Frame n := LinearEquiv.refl ℝ (V n)

theorem identity_ref (n : ℕ) : reference (identityFrame n) = cube n := by
  have he : ⇑(identityFrame n) = id := rfl
  rw [reference, he, Set.image_id]
  rfl

theorem identity_cov (g : Density n) :
    normalizedCov g (identityFrame n) = (3 : ℝ) • cov g := by
  have he : mat (identityFrame n).symm = 1 := by
    change LinearMap.toMatrix' (LinearMap.id : V n →ₗ[ℝ] V n) = _
    simp
  rw [normalizedCov, he, transpose_one, Matrix.one_mul, Matrix.mul_one]

namespace Cuts

variable {X : Cuts b M B}

theorem cube_ratio (h : X.TailEstimate) :
    Tendsto (fun n => tv (X.laws n) (cube n) / rate b n) atTop (𝓝 1) := by
  apply (h 0 le_rfl).congr'
  filter_upwards [X.bodies] with n hn
  rw [laws, tv_cut hn.1 (fun _ hx => hx.1)]
  simp [inflated,K]

theorem distance_ratio (hb : 0 < b) (h : X.TailEstimate) (hd : X.Displacement) :
    Tendsto (fun n => d (X.laws n) / rate b n) atTop (𝓝 1) := by
  obtain ⟨L,hL,hd⟩ := hd
  have hupper (n : ℕ) : d (X.laws n) ≤ tv (X.laws n) (cube n) := by
    rw [← identity_ref n]
    exact ciInf_le (f := fun A : Frame n => tv (X.laws n) (reference A))
      ⟨0, by rintro _ ⟨A,rfl⟩; exact tv_nonneg _ _⟩ _
  have hboth := (h L hL).min (cube_ratio h)
  rw [min_self] at hboth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth (cube_ratio h) ?_
    ((rate_pos hb).mono fun n hn => div_le_div_of_nonneg_right (hupper n) hn.le)
  filter_upwards [hd, X.levels, rate_pos hb, X.bodies] with n hdn hn hr hK
  have hE : Body (X.inflated L n) :=
    (cut_body (axes (B n) X.O) (s := fun j => X.s n j + L * rate b n)
      (fun j => add_pos_of_pos_of_nonneg (hn j).1 (mul_nonneg hL hr.le))).1
  let _ : Nonempty (Frame n) := ⟨identityFrame n⟩
  rw [min_div_div_right hr.le]
  apply div_le_div_of_nonneg_right _ hr.le
  apply le_ciInf
  intro A
  by_cases ha : tv (X.laws n) (reference A) ≤ tv (X.laws n) (cube n)
  · obtain ⟨P,hP,hp⟩ := hdn A ha
    rw [← hP]
    refine (min_le_left _ _).trans (displaced_outside hK.1 hE P ?_)
    intro x hx hpx
    refine ⟨hx, fun j => ?_⟩
    have hh := hp x hx j
    rw [dotProduct_sub] at hh
    exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hh).1,
      (abs_le.mp hh).2,(abs_le.mp (hpx.2 j)).1,(abs_le.mp (hpx.2 j)).2]))
  · exact (min_le_right _ _).trans (le_of_not_ge ha)

theorem regime (hb : 0 < b) (h : X.TailEstimate) (hd : X.Displacement) :
    Regime X.laws b := by
  obtain ⟨hp,h₀,hb'⟩ := rate_transfer hb (distance_ratio hb h hd)
  exact ⟨(X.law_center.and hp).mono fun _ hn => ⟨hn.1.1,hn.1.2,hn.2⟩, h₀, hb'⟩

end Cuts

end Envelope
end Diagonal

