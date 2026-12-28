-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchBody
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

namespace Potential

variable {f : Density n} (P : Potential f) {k : ℕ}

def joinV (n k : ℕ) : (V n × V k) ≃ᵐ V (n+k) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem join_volume (n k : ℕ) : MeasurePreserving (joinV n k) :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => ℝ))

@[simp] theorem join_left (x : V n) (y : V k) (i : Fin n) :
    joinV n k (x,y) (Fin.castAdd k i) = x i := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv _
    (finSumFinEquiv (Sum.inl i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem join_right (x : V n) (y : V k) (i : Fin k) :
    joinV n k (x,y) (Fin.natAdd n i) = y i := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv _
    (finSumFinEquiv (Sum.inr i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem split_integral {u : Density (n+k)} (hi : Integrable u) :
    (∫ z, u z) = ∫ x : V n, ∫ y : V k, u (joinV n k (x,y)) := by
  rw [← (join_volume n k).integral_comp']
  exact integral_prod _ ((join_volume n k).integrable_comp_of_integrable hi)

def r (k : ℕ) := Real.rpow (P.mass k / 2 ^ n) (1 / (k : ℝ))

theorem r_pos (hm : 0 < P.mass k) : 0 < P.r k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem r_pow (hk : 0 < k) (hm : 0 < P.mass k) : P.r k ^ k = P.mass k / 2 ^ n := by
  unfold r
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (by positivity) hk.ne'

def base (k : ℕ) (x : V n) : Prop := 0 < f x ∧ P.W x ≤ k

def U (k : ℕ) : Density (n+k) :=
  (P.lift k).indicator (fun _ => ((2 : ℝ)^(n+k))⁻¹)

theorem join_mem (x : V n) (y : V k) :
    joinV n k (x,y) ∈ P.lift k ↔ P.base k x ∧ y ∈ Box.box k (P.height k x / P.r k) := by
  simp only [lift, mem_ofPred_eq, join_left, join_right, base, Box.box, r, and_assoc]

theorem join_U {x : V n} (hx : P.base k x) :
    (fun y => P.U k (joinV n k (x,y))) =
      (Box.box k (P.height k x / P.r k)).indicator (fun _ => ((2 : ℝ)^(n+k))⁻¹) := by
  ext y
  by_cases hy : y ∈ Box.box k (P.height k x / P.r k) <;> simp [U, join_mem, hx, hy]

theorem join_U_zero {x : V n} (hx : ¬P.base k x) (y : V k) :
    P.U k (joinV n k (x,y)) = 0 := by simp [U, join_mem, hx]

theorem not_base {x : V n} (hk : 0 < k) (hx : ¬P.base k x) : P.horiz k x = 0 := by
  have hh : P.height k x = 0 := by
    unfold height
    split
    next hp =>
      have hlt := lt_of_not_ge (fun h => hx ⟨hp, h⟩)
      exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < (k : ℝ))).mpr
        (by simpa using hlt.le)))
    next => rfl
  simp [horiz, hh, hk.ne']

theorem marginal (hk : 0 < k) (hm : 0 < P.mass k) (x : V n) :
    (∫ y : V k, P.U k (joinV n k (x,y))) = P.horiz k x := by
  by_cases hx : P.base k x
  · rw [P.join_U hx, Box.box_mass, max_eq_left (div_nonneg (P.height_nonneg k x) (P.r_pos hm).le),
      mul_pow, div_pow, P.r_pow hk hm, pow_add]
    unfold horiz
    field_simp
  · simp [P.join_U_zero hx, P.not_base hk hx]

theorem fiber_first (x : V n) (i : Fin k) :
    (∫ y : V k, y i * P.U k (joinV n k (x,y))) = 0 := by
  by_cases hx : P.base k x
  · have he := P.join_U hx
    simp_rw [show ∀ y, P.U k (joinV n k (x,y)) = _ from congrFun he]
    exact Box.box_first _ _ _
  · simp [P.join_U_zero hx]

theorem fiber_second (hk : 0 < k) (hm : 0 < P.mass k) (x : V n) (i j : Fin k) :
    (∫ y : V k, y i * y j * P.U k (joinV n k (x,y))) =
      (if i = j then (P.height k x / P.r k)^2 / 3 else 0) * P.horiz k x := by
  by_cases hx : P.base k x
  · rw [← P.marginal hk hm x]
    have he := P.join_U hx
    simp_rw [show ∀ y, P.U k (joinV n k (x,y)) = _ from congrFun he]
    exact (Box.box_second _ _ _ _).trans (by rw [Box.box_mass])
  · simp [P.join_U_zero hx, P.not_base hk hx]

def left (k : ℕ) (z : V (n+k)) : V n := fun i => z (Fin.castAdd k i)

theorem lift_iff (hk : 0 < k) (hm : 0 < P.mass k) (z : V (n+k)) :
    z ∈ P.lift k ↔ 0 < f (left k z) ∧ ∀ j : Fin k,
      P.W (left k z) + (k : ℝ) * P.r k * |z (Fin.natAdd n j)| ≤ k := by
  have hr := P.r_pos hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let x := left k z
  change (0 < f x ∧ P.W x ≤ k ∧ ∀ j, |z (Fin.natAdd n j)| ≤ P.height k x / P.r k) ↔ _
  have he (hx : 0 < f x) (hl : P.W x ≤ k) (j : Fin k) :
      |z (Fin.natAdd n j)| ≤ P.height k x / P.r k ↔
      P.W x + (k : ℝ) * P.r k * |z (Fin.natAdd n j)| ≤ k := by
    have hh : 0 ≤ 1 - P.W x / k := sub_nonneg.mpr ((div_le_iff₀ hk').mpr (by simpa using hl))
    simp only [height, hx, ↓reduceIte, max_eq_right hh]
    rw [le_div_iff₀ hr, le_sub_comm, div_le_iff₀ hk']
    constructor <;> intro h <;> linarith
  refine ⟨fun h => ⟨h.1, fun j => (he h.1 h.2.1 j).mp (h.2.2 j)⟩, ?_⟩
  rintro ⟨hx, h⟩
  have hl : P.W x ≤ k := (le_add_of_nonneg_right (by positivity :
    0 ≤ (k : ℝ) * P.r k * |z (Fin.natAdd n ⟨0,hk⟩)|)).trans (h ⟨0,hk⟩)
  exact ⟨hx, hl, fun j => (he hx hl j).mpr (h j)⟩

theorem lift_closed (hk : 0 < k) (hm : 0 < P.mass k) : IsClosed (P.lift k) := by
  let a := fun (i : Fin k) (z : V (n+k)) =>
    Real.exp ((k : ℝ) * P.r k * |z (Fin.natAdd n i)| - k) / P.M
  have ha (i : Fin k) : Continuous (a i) := by unfold a; fun_prop
  have he : P.lift k = ⋂ i : Fin k, {z | 0 ≤ f (left k z) + -a i z} := by
    ext z
    rw [P.lift_iff hk hm]
    simp only [mem_iInter, mem_ofPred_eq, ← sub_eq_add_neg, sub_nonneg]
    have hh (i : Fin k) (hx : 0 < f (left k z)) :
        a i z ≤ f (left k z) ↔ P.W (left k z) + (k : ℝ) * P.r k * |z (Fin.natAdd n i)| ≤ k := by
      unfold a
      rw [div_le_iff₀ P.pos, mul_comm (f _), ← P.rep _ hx, Real.exp_le_exp]
      constructor <;> intro h <;> linarith
    constructor
    · exact fun h i => (hh i h.1).mpr (h.2 i)
    · intro h
      have hx : 0 < f (left k z) :=
        lt_of_lt_of_le (div_pos (Real.exp_pos _) P.pos) (h ⟨0,hk⟩)
      exact ⟨hx, fun i => (hh i hx).mp (h i)⟩
  rw [he]
  have hl : Continuous (left (n := n) k) := continuous_pi fun i => continuous_apply _
  exact isClosed_iInter fun i =>
    ((P.law.upper.comp hl).add (ha i).neg.upperSemicontinuous).isClosed_preimage 0

theorem lift_convex (hk : 0 < k) (hm : 0 < P.mass k) : Convex ℝ (P.lift k) := by
  intro u hu v hv a b ha hb hab
  rw [P.lift_iff hk hm] at hu hv ⊢
  have hl : left k (a • u + b • v) = a • left k u + b • left k v := rfl
  have hux : left k u ∈ {x | 0 < f x} := hu.1
  have hvx : left k v ∈ {x | 0 < f x} := hv.1
  have hx : 0 < f (left k (a • u + b • v)) := P.law.concave.1 hux hvx ha hb hab
  have ht : P.W (left k (a • u + b • v)) ≤ a * P.W (left k u) + b * P.W (left k v) := by
    have hw (x) (h : 0 < f x) : P.W x = -(Real.log P.M + Real.log (f x)) := by
      have e := congrArg Real.log (P.rep x h)
      rw [Real.log_exp, Real.log_mul P.pos.ne' h.ne'] at e
      linarith
    rw [hw _ hx, hw _ hu.1, hw _ hv.1, hl]
    have h := P.law.concave.2 hux hvx ha hb hab
    simp only [smul_eq_mul] at h
    linarith [congrArg (fun t => t * Real.log P.M) hab]
  refine ⟨hx, fun j => ?_⟩
  have hr := P.r_pos hm
  let i := Fin.natAdd n j
  have he : |(a • u + b • v) i| ≤ a * |u i| + b * |v i| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * u i) (b * v i)
  have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ (k : ℝ) * P.r k by positivity)
  unfold i at hs
  linarith only [ht, hs, mul_le_mul_of_nonneg_left (hu.2 j) ha,
    mul_le_mul_of_nonneg_left (hv.2 j) hb, congrArg (fun t : ℝ => t * k) hab]

theorem join_continuous (n k : ℕ) : Continuous (joinV n k) := by
  apply continuous_pi
  intro i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    change Continuous fun p : V n × V k => joinV n k p (Fin.castAdd k j)
    simp_rw [show ∀ p : V n × V k, joinV n k p (Fin.castAdd k j) = p.1 j from
      fun p => join_left p.1 p.2 j]
    exact (continuous_apply j).comp continuous_fst
  | inr j =>
    change Continuous fun p : V n × V k => joinV n k p (Fin.natAdd n j)
    simp_rw [show ∀ p : V n × V k, joinV n k p (Fin.natAdd n j) = p.2 j from
      fun p => join_right p.1 p.2 j]
    exact (continuous_apply j).comp continuous_snd

theorem lift_compact (hk : 0 < k) (hm : 0 < P.mass k) : IsCompact (P.lift k) := by
  have hr := P.r_pos hm
  have hbase := LogConcaveEntropy278.compact_superlevel P.law.nonneg P.law.mass P.law.upper
    P.law.concave (div_pos (Real.exp_pos (-(k : ℝ))) P.pos)
  have hb : IsCompact (Box.box k (1 / P.r k)) := by
    have he : Box.box k (1 / P.r k) =
        Icc (fun _ => -(1 / P.r k)) (fun _ => 1 / P.r k) := by
      ext y
      exact ⟨fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩,
        fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩⟩
    rw [he]
    exact isCompact_Icc
  apply ((hbase.prod hb).image (join_continuous n k)).of_isClosed_subset (P.lift_closed hk hm)
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := (joinV n k).surjective z
  obtain ⟨hx, hy⟩ := (P.join_mem x y).mp hz
  refine ⟨(x,y), ⟨?_, ?_⟩, rfl⟩
  · change Real.exp (-(k : ℝ)) / P.M ≤ f x
    rw [div_le_iff₀ P.pos, mul_comm, ← P.rep x hx.1, Real.exp_le_exp]
    exact neg_le_neg hx.2
  · have hh : P.height k x ≤ 1 :=
      by unfold height; split
         · exact max_le zero_le_one (sub_le_self _ (div_nonneg (P.wpos _ hx.1) (by positivity)))
         · exact zero_le_one
    intro i
    exact (hy i).trans (div_le_div_of_nonneg_right hh hr.le)

theorem lift_volume (hk : 0 < k) (hm : 0 < P.mass k) :
    volume.real (P.lift k) = 2 ^ (n+k) := by
  have hc := P.lift_compact hk hm
  have hi : Integrable (P.U k) := (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const hc.measure_lt_top.ne)
  have he : (∫ z, P.U k z) = 1 := by
    rw [split_integral (n := n) (k := k) hi]
    simp_rw [P.marginal hk hm]
    unfold horiz
    rw [integral_div]
    exact div_self hm.ne'
  unfold U at he
  rw [integral_indicator hc.measurableSet, setIntegral_const, smul_eq_mul,
    ← div_eq_mul_inv, div_eq_iff (by positivity), one_mul] at he
  exact he

theorem lift_body (hk : 0 < k) (hm : 0 < P.mass k) : Body (P.lift k) := by
  have hc := P.lift_convex hk hm
  refine ⟨P.lift_compact hk hm, hc, (hc.addHaar_pos_iff_interior_nonempty (μ := volume)).mp ?_⟩
  by_contra! h
  have hv := P.lift_volume hk hm
  rw [Measure.real_def, nonpos_iff_eq_zero.mp h, ENNReal.toReal_zero] at hv
  exact (by positivity : (0 : ℝ) < 2 ^ (n+k)).ne hv

theorem U_eq (hk : 0 < k) (hm : 0 < P.mass k) : uniform (P.lift k) = P.U k := by
  unfold uniform
  rw [P.lift_volume hk hm]
  rfl

theorem join_cube (x : V n) (y : V k) :
    joinV n k (x,y) ∈ Q (n+k) ↔ x ∈ Q n ∧ y ∈ Q k := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd k i),
      fun j => by simpa using h (Fin.natAdd n j)⟩
  · rintro ⟨hx, hy⟩ i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => simpa using (show |joinV n k (x,y) (Fin.castAdd k j)| ≤ 1 by simpa using hx j)
    | inr j => simpa using (show |joinV n k (x,y) (Fin.natAdd n j)| ≤ 1 by simpa using hy j)

theorem cube_marginal (x : V n) (k : ℕ) :
    (∫ y : V k, cube (n+k) (joinV n k (x,y))) = cube n x := by
  by_cases hx : x ∈ Q n
  · have he : (fun y => cube (n+k) (joinV n k (x,y))) =
        (Box.box k 1).indicator (fun _ => ((2 : ℝ)^(n+k))⁻¹) := by
      ext y
      by_cases hy : y ∈ Q k
      · rw [cube_eq_on ((join_cube _ _).mpr ⟨hx,hy⟩),
          indicator_of_mem (show y ∈ Box.box k 1 from hy)]
      · rw [cube_off_Q _ (fun h => hy ((join_cube _ _).mp h).2),
          indicator_of_notMem (show y ∉ Box.box k 1 from hy)]
    rw [he, Box.box_mass, cube_eq_on hx, max_eq_left zero_le_one, mul_one, pow_add]
    field_simp
  · have he (y : V k) : cube (n+k) (joinV n k (x,y)) = 0 :=
      cube_off_Q _ (fun h => hx ((join_cube _ _).mp h).1)
    simp [he, cube_off_Q x hx]

theorem fiber_order (x : V n) (k : ℕ) :
    (∀ y : V k, P.U k (joinV n k (x,y)) ≤ cube (n+k) (joinV n k (x,y))) ∨
    (∀ y : V k, cube (n+k) (joinV n k (x,y)) ≤ P.U k (joinV n k (x,y))) := by
  have hu (y : V k) : 0 ≤ P.U k (joinV n k (x,y)) := by
    unfold U
    exact indicator_nonneg (fun _ _ => by positivity) _
  by_cases hx : x ∈ Q n
  · by_cases hb : P.base k x
    · rcases le_total (P.height k x / P.r k) 1 with h|h
      · left
        intro y
        by_cases hy : joinV n k (x,y) ∈ P.lift k
        · have hq : y ∈ Q k := fun i => (((P.join_mem _ _).mp hy).2 i).trans h
          rw [cube_eq_on ((join_cube _ _).mpr ⟨hx,hq⟩), U, indicator_of_mem hy]
        · rw [U, indicator_of_notMem hy]
          exact (cube_isLaw _).nonneg _
      · right
        intro y
        by_cases hy : y ∈ Q k
        · have hmem := (P.join_mem x y).mpr ⟨hb, fun i => (hy i).trans h⟩
          rw [cube_eq_on ((join_cube _ _).mpr ⟨hx,hy⟩), U, indicator_of_mem hmem]
        · rw [cube_off_Q _ (fun h' => hy ((join_cube _ _).mp h').2)]
          exact hu y
    · left
      intro y
      rw [P.join_U_zero hb]
      exact (cube_isLaw _).nonneg _
  · right
    intro y
    rw [cube_off_Q _ (fun h => hx ((join_cube _ _).mp h).1)]
    exact hu y

theorem nested_integral {α : Type*} [MeasureSpace α] {u v : α → ℝ}
    (hu : Integrable u) (hv : Integrable v) (ho : (∀ x, u x ≤ v x) ∨ (∀ x, v x ≤ u x)) :
    (∫ x, |u x - v x|) = |(∫ x, u x) - ∫ x, v x| := by
  rw [← integral_sub hu hv]
  cases ho with
  | inl h =>
    have h' : ∀ x, u x - v x ≤ 0 := fun x => sub_nonpos.mpr (h x)
    rw [abs_of_nonpos (integral_nonpos h'), ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => abs_of_nonpos (h' x))
  | inr h =>
    have h' : ∀ x, 0 ≤ u x - v x := fun x => sub_nonneg.mpr (h x)
    rw [abs_of_nonneg (integral_nonneg h')]
    exact integral_congr_ae (.of_forall fun x => abs_of_nonneg (h' x))

theorem lift_tv (hk : 0 < k) (hm : 0 < P.mass k) :
    tv (uniform (P.lift k)) (cube (n+k)) = tv (P.horiz k) (cube n) := by
  have hu := (P.lift_body hk hm).isLaw.integrable
  rw [P.U_eq hk hm] at hu ⊢
  have hv := (cube_isLaw (n+k)).integrable
  have hi : Integrable fun z => |P.U k z - cube (n+k) z| := (hu.sub hv).abs
  unfold tv
  rw [split_integral (n := n) (k := k) hi]
  congr 1
  have h1 : Integrable (fun p : V n × V k => P.U k (joinV n k p))
      (volume.prod volume) := (join_volume n k).integrable_comp_of_integrable hu
  have h2 : Integrable (fun p : V n × V k => cube (n+k) (joinV n k p))
      (volume.prod volume) := (join_volume n k).integrable_comp_of_integrable hv
  apply integral_congr_ae
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx hy
  rw [nested_integral hx hy (P.fiber_order x k), P.marginal hk hm, cube_marginal]

open LogConcaveEntropy278.Affine (integrable_coord integrable_coord_mul)

theorem mean_proj (hk : 0 < k) (hm : 0 < P.mass k) (i : Fin n) :
    mean (uniform (P.lift k)) (Fin.castAdd k i) = P.expect k (fun x => x i) := by
  have hf := (P.lift_body hk hm).isLaw
  have hi := integrable_coord hf.asLogLaw.law hf.finiteMoments (Fin.castAdd k i)
  unfold mean expect
  rw [split_integral (n := n) (k := k) hi, P.U_eq hk hm]
  simp_rw [join_left, integral_const_mul, P.marginal hk hm]

theorem mean_vertical (hk : 0 < k) (hm : 0 < P.mass k) (i : Fin k) :
    mean (uniform (P.lift k)) (Fin.natAdd n i) = 0 := by
  have hf := (P.lift_body hk hm).isLaw
  have hi := integrable_coord hf.asLogLaw.law hf.finiteMoments (Fin.natAdd n i)
  unfold mean
  rw [split_integral (n := n) (k := k) hi, P.U_eq hk hm]
  simp_rw [join_right, P.fiber_first, integral_zero]

theorem raw_proj (hk : 0 < k) (hm : 0 < P.mass k) :
    topBlock (n := n) (raw (uniform (P.lift k))) = P.mean2 k := by
  have hf := (P.lift_body hk hm).isLaw
  ext i j
  have hi := integrable_coord_mul hf.asLogLaw.law hf.finiteMoments (Fin.castAdd k i)
    (Fin.castAdd k j)
  simp only [topBlock, Matrix.submatrix_apply, raw, Matrix.of_apply, mean2, expect]
  rw [split_integral (n := n) (k := k) hi, P.U_eq hk hm]
  simp_rw [join_left, integral_const_mul, P.marginal hk hm]

theorem raw_mixed (hk : 0 < k) (hm : 0 < P.mass k) (i : Fin k) (j : Fin n) :
    raw (uniform (P.lift k)) (Fin.natAdd n i) (Fin.castAdd k j) = 0 := by
  have hf := (P.lift_body hk hm).isLaw
  have hi := integrable_coord_mul hf.asLogLaw.law hf.finiteMoments (Fin.natAdd n i)
    (Fin.castAdd k j)
  simp only [raw, Matrix.of_apply]
  rw [split_integral (n := n) (k := k) hi, P.U_eq hk hm]
  have he (x : V n) (y : V k) :
      y i * x j * P.U k (joinV n k (x,y)) = x j * (y i * P.U k (joinV n k (x,y))) := by ring
  simp_rw [join_left, join_right, he, integral_const_mul, P.fiber_first, mul_zero, integral_zero]

theorem raw_vertical (hk : 0 < k) (hm : 0 < P.mass k) (i j : Fin k) :
    raw (uniform (P.lift k)) (Fin.natAdd n i) (Fin.natAdd n j) =
      if i = j then P.vertical k / (P.r k ^ 2 * 3) else 0 := by
  have hf := (P.lift_body hk hm).isLaw
  have hi := integrable_coord_mul hf.asLogLaw.law hf.finiteMoments (Fin.natAdd n i)
    (Fin.natAdd n j)
  simp only [raw, Matrix.of_apply]
  rw [split_integral (n := n) (k := k) hi, P.U_eq hk hm]
  simp_rw [join_right, P.fiber_second hk hm]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    have he (x : V n) : (P.height k x / P.r k)^2 / 3 * P.horiz k x =
        (P.height k x ^ 2 * P.horiz k x) / (P.r k ^ 2 * 3) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [he, integral_div]
    rfl
  · simp [h]

theorem cov_raw {m : ℕ} {g : Density m} (hf : IsLaw g) (i j : Fin m) :
    cov g i j = raw g i j - mean g i * mean g j := by
  have h1 := integrable_coord hf.asLogLaw.law hf.finiteMoments
  have h2 := integrable_coord_mul hf.asLogLaw.law hf.finiteMoments i j
  let a := mean g i
  let b := mean g j
  have he : (fun x => (x - mean g) i * (x - mean g) j * g x) =
      fun x => x i * x j * g x - (b * (x i * g x) + a * (x j * g x)) + (a*b) * g x := by
    funext x
    simp only [Pi.sub_apply, a, b]
    ring
  have hm : Integrable fun x => b * (x i * g x) + a * (x j * g x) :=
    ((h1 i).const_mul b).add ((h1 j).const_mul a)
  have hs : Integrable fun x => x i * x j * g x - (b * (x i * g x) + a * (x j * g x)) :=
    h2.sub hm
  simp only [cov, raw, Matrix.of_apply, he]
  rw [integral_add hs (hf.integrable.const_mul _), integral_sub h2 hm,
    integral_add ((h1 i).const_mul _) ((h1 j).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hf.mass]
  change _ - (b * a + a * b) + (a*b) * 1 = _ - a * b
  ring

theorem lift_det (hk : 0 < k) (hm : 0 < P.mass k) :
    ((3 : ℝ) • cov (uniform (P.lift k))).det =
      3 ^ n * (P.sigma k).det * P.vertical k ^ k / (P.mass k / 2 ^ n)^2 := by
  have hf := (P.lift_body hk hm).isLaw
  let A := (3 : ℝ) • cov (uniform (P.lift k))
  let D := Matrix.diagonal (fun _ : Fin k => P.vertical k / P.r k ^ 2)
  let B := A.submatrix (Fin.castAdd k) (Fin.natAdd n)
  have he : A.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks ((3 : ℝ) • P.sigma k) B 0 D := by
    ext i j
    cases i <;> cases j
    · rename_i i j
      have hr : raw (uniform (P.lift k)) (Fin.castAdd k i) (Fin.castAdd k j) =
          P.mean2 k i j := congrArg (fun M : Mat n => M i j) (P.raw_proj hk hm)
      change (3 : ℝ) * cov (uniform (P.lift k)) (Fin.castAdd k i) (Fin.castAdd k j) =
        3 * (P.sigma k i j)
      rw [cov_raw hf, hr, P.mean_proj hk hm, P.mean_proj hk hm]
      rfl
    · rfl
    · rename_i i j
      change (3 : ℝ) * cov (uniform (P.lift k)) (Fin.natAdd n i) (Fin.castAdd k j) = 0
      rw [cov_raw hf, P.raw_mixed hk hm, P.mean_vertical hk hm]
      ring
    · rename_i i j
      change (3 : ℝ) * cov (uniform (P.lift k)) (Fin.natAdd n i) (Fin.natAdd n j) = D i j
      rw [cov_raw hf, P.raw_vertical hk hm, P.mean_vertical hk hm]
      unfold D
      rw [Matrix.diagonal_apply]
      split <;> ring
  have hd := congrArg Matrix.det he
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul (P.sigma k),
    Fintype.card_fin, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_pow, pow_right_comm, P.r_pow hk hm] at hd
  change A.det = _
  rw [hd]
  ring

theorem identities (hk : 0 < k) (hm : 0 < P.mass k) : P.FiberIdentities k :=
  ⟨P.lift_body hk hm, P.lift_volume hk hm, P.lift_tv hk hm,
    P.raw_proj hk hm, P.lift_det hk hm⟩

theorem geometry : LiftGeometry := by
  intro m g H
  filter_upwards [eventually_gt_atTop 0, H.mass_limit.eventually (lt_mem_nhds H.pos)]
    with j hj hm
  exact H.identities hj hm

end Potential

end Match
end Diagonal

