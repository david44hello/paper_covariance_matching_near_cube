-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.MatchQuadratic
public import Diagonal.MatchRows
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Match

variable {n : ℕ}

variable {s : Fin n → Bool} {K : Set (V n)}

def mix (s : Fin n → Bool) (x y : V n) : V n := fun i => if s i then x i else y i

def swapIx (s : Fin n → Bool) : Equiv.Perm (Fin n ⊕ Fin n) where
  toFun := Sum.elim (fun i => if s i then Sum.inl i else Sum.inr i)
    (fun i => if s i then Sum.inr i else Sum.inl i)
  invFun := Sum.elim (fun i => if s i then Sum.inl i else Sum.inr i)
    (fun i => if s i then Sum.inr i else Sum.inl i)
  left_inv := by rintro (i|i) <;> cases hi : s i <;> simp [hi]
  right_inv := by rintro (i|i) <;> cases hi : s i <;> simp [hi]

def swapCube (s : Fin n → Bool) : (V n × V n) ≃ᵐ (V n × V n) :=
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)
  e.symm.trans ((MeasurableEquiv.arrowCongr' (swapIx s) (MeasurableEquiv.refl ℝ)).trans e)

theorem swapCube_volume (s : Fin n → Bool) : MeasurePreserving (swapCube s) :=
  ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).comp
    (volume_preserving_arrowCongr' (swapIx s) (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume))).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => ℝ))

theorem swapCube_apply (s : Fin n → Bool) (x y : V n) :
    swapCube s (x,y) = (mix s x y, mix s y x) := by
  ext i
  · change (Sum.elim x y (if s i then Sum.inl i else Sum.inr i)) = _
    cases h : s i <;> simp [h, mix]
  · change (Sum.elim x y (if s i then Sum.inr i else Sum.inl i)) = _
    cases h : s i <;> simp [h, mix]

theorem swap_preimage (s : Fin n → Bool) :
    swapCube s ⁻¹' (Q n ×ˢ Q n) = Q n ×ˢ Q n := by
  have h (x y : V n) (hx : x ∈ Q n) (hy : y ∈ Q n) : mix s x y ∈ Q n := by
    intro i
    cases hi : s i <;> simp [mix, hi, hx i, hy i]
  ext ⟨x,y⟩
  rw [mem_preimage, swapCube_apply, mem_prod, mem_prod]
  constructor
  · intro ht
    have hm (x y : V n) : mix s (mix s x y) (mix s y x) = x := by
      ext i
      cases hi : s i <;> simp [mix, hi]
    exact ⟨by simpa only [hm] using h _ _ ht.1 ht.2, by simpa only [hm] using h _ _ ht.2 ht.1⟩
  · exact fun ht => ⟨h _ _ ht.1 ht.2, h _ _ ht.2 ht.1⟩

theorem mix_cont (s : Fin n → Bool) :
    Continuous (fun p : V n × V n => mix s p.1 p.2) := by
  apply continuous_pi
  intro i
  cases hi : s i
  · simpa [mix, hi, Function.comp_def] using ((continuous_apply i).comp (continuous_snd (X := V n) (Y := V n)))
  · simpa [mix, hi, Function.comp_def] using ((continuous_apply i).comp (continuous_fst (X := V n) (Y := V n)))

/-- Averaging a scalar inequality on sections by independent cube resampling. -/
theorem by_sections (hK : IsClosed K) (s : Fin n → Bool) {g : Density n} (hg : Continuous g)
    (h : ∀ x : V n,
      0 ≤ ∫ y in Q n \ (mix s x ⁻¹' K), g (mix s x y)) :
    0 ≤ ∫ z in Q n \ K, g z := by
  let F := Kᶜ.indicator g
  let Z := fun p : V n × V n => F (mix s p.1 p.2)
  have hi : IntegrableOn Z (Q n ×ˢ Q n) (volume.prod volume) := by
    have hc := hg.comp (mix_cont s)
    have hj : IntegrableOn (fun p : V n × V n => g (mix s p.1 p.2)) (Q n ×ˢ Q n)
        (volume.prod volume) :=
      hc.continuousOn.integrableOn_compact ((Q_body _).1.prod (Q_body _).1)
    have he : Z = ((fun p : V n × V n => mix s p.1 p.2) ⁻¹' Kᶜ).indicator
        (fun p => g (mix s p.1 p.2)) := by
      ext p
      by_cases h : mix s p.1 p.2 ∈ K <;> simp [Z, F, h]
    rw [he]
    exact hj.indicator ((mix_cont s).measurable hK.measurableSet.compl)
  have hp : 0 ≤ ∫ p in Q n ×ˢ Q n, Z p ∂volume.prod volume := by
    rw [setIntegral_prod _ hi]
    apply integral_nonneg
    intro x
    have hm : Continuous (mix s x) := (mix_cont s).comp (continuous_const.prodMk continuous_id)
    have he : (fun y => Z (x,y)) = (mix s x ⁻¹' Kᶜ).indicator (fun y => g (mix s x y)) := by
      ext y
      by_cases h : mix s x y ∈ K <;> simp [Z, F, h]
    change 0 ≤ ∫ y in Q n, Z (x,y)
    rw [he, setIntegral_indicator (hm.measurable hK.measurableSet.compl)]
    exact h x
  have hv := (swapCube_volume s).setIntegral_preimage_emb (swapCube s).measurableEmbedding
    (fun p => F p.1 * (1:ℝ)) (Q n ×ˢ Q n)
  rw [swap_preimage] at hv
  have he : (fun p => F (swapCube s p).1 * (1:ℝ)) = Z := by
    ext ⟨x,y⟩
    simp [Z, swapCube_apply]
  rw [he] at hv
  change (∫ p in Q n ×ˢ Q n, Z p ∂volume.prod volume) =
    ∫ p in Q n ×ˢ Q n, F p.1 * (1:ℝ) ∂volume.prod volume at hv
  rw [setIntegral_prod_mul F (fun _ : V n => (1:ℝ)), setIntegral_const, smul_eq_mul, volume_Q, mul_one] at hv
  unfold F at hv
  rw [setIntegral_indicator hK.measurableSet.compl] at hv
  exact nonneg_of_mul_nonneg_left (hp.trans_eq hv) (by positivity)

/-- Test the squared section mean against a free linear form and complete
the square. This version allows the unused coordinates of a cylinder. -/
def sectionForm (C : ℝ) (s : Fin n → Bool) (v y : V n) :=
  C * ((∑ i, if s i = false then 3 * (y i * y i) - 1 else 0) + (C + 1)) +
    (∑ i, 3 * (v i)^2) - 2 * ∑ i, 3 * (v i * y i)

def SectionMean (C : ℝ) : Prop :=
  ∀ {m : ℕ} (S : Set (V m)), IsClosed S → Convex ℝ S →
    ∀ (s : Fin m → Bool), (∀ x y, mix s x y ∈ S ↔ y ∈ S) →
      ∀ v : V m, (∀ i, s i = true → v i = 0) →
        0 ≤ ∫ y in Q m \ S, sectionForm C s v y

def cut (s : Fin n → Bool) (A : Mat n) : Mat n :=
  Matrix.of fun i j => if s i = false ∧ s j = true then A i j else 0

def vector (A : Mat n) (x : V n) : V n := fun i => lin (A i) x

theorem section_test {C : ℝ} (hm : SectionMean C) (hK : Body K) (s : Fin n → Bool)
    (A : Mat n) (t : ℝ) :
    0 ≤ ∫ z in Q n \ K, sectionForm C s (t • vector (cut s A) z) z := by
  let B := cut s A
  have hc : Continuous (fun z => sectionForm C s (t • vector B z) z) := by
    have hl (i) : Continuous (fun z => (t • vector B z) i) :=
      continuous_const.mul (lin_cont _)
    unfold sectionForm
    refine Continuous.sub (Continuous.add (continuous_const.mul
      (Continuous.add ?_ continuous_const)) ?_) (continuous_const.mul ?_)
    · apply continuous_finsetSum
      intro i _
      cases hi : s i <;> simp <;> fun_prop
    · exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hl i).pow 2)
    · exact continuous_finsetSum _ fun i _ => continuous_const.mul ((hl i).mul (continuous_apply i))
  apply by_sections hK.1.isClosed s hc
  intro x
  have hmc : Continuous (mix s x) := (mix_cont s).comp (continuous_const.prodMk continuous_id)
  let S := mix s x ⁻¹' K
  have hcv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    have e : mix s x (a • u + b • v) = a • mix s x u + b • mix s x v := by
      ext i
      cases hi : s i <;> simp [mix, hi]
      linear_combination -x i * hab
    exact show mix s x (a • u + b • v) ∈ K by rw [e]; exact hK.2.1 hu hv ha hb hab
  have hcy (u v) : mix s u v ∈ S ↔ v ∈ S := by
    have e : mix s x (mix s u v) = mix s x v := by
      ext i
      cases hi : s i <;> simp [mix, hi]
    simp [S, e]
  have hz (i) (hi : s i = true) : (t • vector B x) i = 0 := by
    simp [vector, B, cut, hi, lin]
  have hvec (y) : vector B (mix s x y) = vector B x := by
    ext i
    unfold vector lin
    apply Finset.sum_congr rfl
    intro j _
    cases h : s j <;> simp [B, cut, mix, h]
  have he (y) : sectionForm C s (t • vector B (mix s x y)) (mix s x y) =
      sectionForm C s (t • vector B x) y := by
    rw [hvec]
    have h1 (i) :
        (if s i = false then 3 * (mix s x y i * mix s x y i) - 1 else 0) =
        (if s i = false then 3 * (y i * y i) - 1 else 0) := by
      cases hi : s i <;> simp [hi, mix]
    have h2 (i) : 3 * ((t • vector B x) i * mix s x y i) =
        3 * ((t • vector B x) i * y i) := by
      cases hi : s i
      · simp [mix, hi]
      · rw [hz i hi, zero_mul, zero_mul]
    simp only [sectionForm, h1, h2]
  simp only [he]
  exact hm S (hK.1.isClosed.preimage hmc) hcv s hcy _ hz

def avg (S : Set (V n)) (g : Density n) := (∫ x in S, g x) * ((2 : ℝ)^n)⁻¹

def fraction (S : Set (V n)) := volume.real S * ((2 : ℝ)^n)⁻¹

variable {S : Set (V n)}

theorem int_c (hs : S ⊆ Q n) {g : Density n} (hg : Continuous g) : IntegrableOn g S :=
  (hg.continuousOn.integrableOn_compact (Q_body n).1).mono_set hs

theorem avg_sum (hs : S ⊆ Q n) {g : Fin n → Density n} (hg : ∀ i, Continuous (g i)) :
    avg S (fun x => ∑ i, g i x) = ∑ i, avg S (g i) := by
  unfold avg
  rw [integral_finsetSum _ (fun i _ => int_c hs (hg i)), Finset.sum_mul]

theorem avg_mul (S : Set (V n)) (a : ℝ) (g : Density n) :
    avg S (fun x => a * g x) = a * avg S g := by
  unfold avg
  rw [integral_const_mul, mul_assoc]

theorem avg_product (hs : S ⊆ Q n) (i j : Fin n) :
    avg S (fun x => 3 * (x i * x j)) =
      score S i j + (1 : Mat n) i j * fraction S := by
  have h1 : IntegrableOn (fun x : V n => 3 * (x i * x j)) S := int_c hs (by fun_prop)
  have h2 : IntegrableOn (fun _ : V n => (1 : Mat n) i j) S := int_c hs continuous_const
  simp only [avg, score, Matrix.of_apply, fraction]
  rw [integral_mul_const, integral_sub h1 h2, setIntegral_const, smul_eq_mul]
  ring

theorem avg_lin (hs : S ⊆ Q n) (a : V n) (j : Fin n) :
    avg S (fun x => 3 * (lin a x * x j)) =
      ∑ i, a i * (score S i j + (1 : Mat n) i j * fraction S) := by
  have e (x : V n) : 3 * (lin a x * x j) = ∑ i, a i * (3 * (x i * x j)) := by
    unfold lin
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [avg_sum hs (g := fun i x => a i * (3 * (x i * x j))) (by intros; fun_prop)]
  exact Finset.sum_congr rfl fun i _ => by rw [avg_mul, avg_product hs]

theorem bilinear_score (A : Mat n) (a : V n) :
    (∑ j, ∑ i, a j * a i * A i j) ≤ frob A * ∑ i, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => a p.1 * a p.2) (fun p => A p.2 p.1)
  simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [Finset.sum_comm (f := fun i j => A j i ^ 2), ← frob_sq] at h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  rw [mul_pow]
  convert h using 1
  unfold frob
  ring

theorem avg_sq_lin (hs : S ⊆ Q n) (a : V n) :
    avg S (fun x => 3 * lin a x ^ 2) ≤ (fraction S + frob (score S)) * ∑ i, a i ^ 2 := by
  have he (x : V n) : 3 * lin a x ^ 2 = ∑ j, a j * (3 * (lin a x * x j)) := by
    rw [sq, show lin a x * lin a x = lin a x * (∑ j, a j * x j) by rfl,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  have hc (j) : Continuous (fun x => a j * (3 * (lin a x * x j))) :=
    continuous_const.mul (continuous_const.mul ((lin_cont a).mul (continuous_apply _)))
  rw [avg_sum hs hc]
  have hsum (j) : avg S (fun x => a j * (3 * (lin a x * x j))) =
      (∑ i, a j * a i * score S i j) + fraction S * a j ^ 2 := by
    rw [avg_mul, avg_lin hs, Finset.mul_sum]
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
    simp [Matrix.one_apply, ite_mul, mul_ite]
    ring
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_mul, add_comm (fraction S * _)]
  exact add_le_add_left (bilinear_score (score S) a) _

theorem score_symm (S : Set (V n)) (i j : Fin n) : score S i j = score S j i := by
  unfold score
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp [Matrix.one_apply, eq_comm, mul_comm]

theorem avg_cross (hs : S ⊆ Q n) (s : Fin n → Bool) :
    avg S (fun x => ∑ i, 3 * (vector (cut s (score S)) x i * x i)) = block (score S) s := by
  let H := score S
  let A := cut s H
  have hc (i) : Continuous (fun x => 3 * (lin (A i) x * x i)) :=
    continuous_const.mul ((lin_cont _).mul (continuous_apply _))
  change avg S (fun x => ∑ i, 3 * (lin (A i) x * x i)) = _
  rw [avg_sum hs hc]
  unfold block
  apply Finset.sum_congr rfl
  intro i _
  rw [avg_lin hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [score_symm S j i]
  by_cases hij : i = j
  · subst j
    cases h : s i <;> simp [A, cut, h]
  · simp [A, cut, H, Ne.symm hij, ite_mul, sq]

theorem avg_sq_vector (hs : S ⊆ Q n) (s : Fin n → Bool) :
    avg S (fun x => ∑ i, 3 * vector (cut s (score S)) x i ^ 2) ≤
      (fraction S + frob (score S)) * block (score S) s := by
  let A := cut s (score S)
  have hc (i) : Continuous (fun x => 3 * lin (A i) x ^ 2) :=
    continuous_const.mul ((lin_cont _).pow 2)
  change avg S (fun x => ∑ i, 3 * lin (A i) x ^ 2) ≤ _
  have he : block (score S) s = ∑ i, ∑ j, A i j ^ 2 := by
    simp [block, A, cut, ite_pow]
  rw [avg_sum hs hc, he, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => avg_sq_lin hs (A i)

def diagTerm (s : Fin n → Bool) (i : Fin n) (y : V n) :=
  if s i = false then 3 * (y i * y i) - 1 else 0

theorem diag_cont (s : Fin n → Bool) (i : Fin n) : Continuous (diagTerm s i) := by
  unfold diagTerm
  cases hi : s i <;> simp <;> fun_prop

theorem avg_diag (hs : S ⊆ Q n) (s : Fin n → Bool) (C : ℝ) :
    avg S (fun y => (∑ i, diagTerm s i y) + (C+1)) =
      (∑ i, if s i = false then score S i i else 0) + (C+1) * fraction S := by
  have hi := int_c hs (continuous_finsetSum Finset.univ (fun i _ => diag_cont s i))
  have hconst : IntegrableOn (fun _ => C+1) S := int_c hs continuous_const
  have he (i) : avg S (diagTerm s i) = if s i = false then score S i i else 0 := by
    cases h : s i
    · simp only [avg, score, Matrix.of_apply, Matrix.one_apply_eq, diagTerm, h, ↓reduceIte]
      rw [integral_mul_const]
    · simp [avg, diagTerm, h]
  have hu := avg_sum hs (diag_cont s)
  simp_rw [he] at hu
  unfold avg fraction at *
  rw [integral_add hi hconst, add_mul, hu, setIntegral_const, smul_eq_mul]
  ring

theorem tested_bound {C : ℝ} (hm : SectionMean C) (hK : Body K)
    (s : Fin n → Bool) (t : ℝ) :
    let S := Q n \ K
    let H := score S
    2 * t * block H s ≤ C * ((∑ i, if s i = false then H i i else 0) +
      (C+1) * fraction S) + t ^ 2 * ((fraction S + frob H) * block H s) := by
  let S := Q n \ K
  let H := score S
  let A := cut s H
  let d := fun y => (∑ i, diagTerm s i y) + (C+1)
  let v := fun y => ∑ i, 3 * vector A y i ^ 2
  let w := fun y => ∑ i, 3 * (vector A y i * y i)
  have hs : S ⊆ Q n := sdiff_subset
  have hd : IntegrableOn d S := int_c hs
    ((continuous_finsetSum _ (fun i _ => diag_cont s i)).add continuous_const)
  have hv : IntegrableOn v S := int_c hs (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((lin_cont _).pow 2))
  have hw : IntegrableOn w S := int_c hs (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((lin_cont _).mul (continuous_apply _)))
  have he (x : V n) : sectionForm C s (t • vector A x) x =
      C * d x + t^2 * v x - (2*t) * w x := by
    have hs1 (i : Fin n) : 3 * ((t • vector A x) i)^2 = t^2 * (3 * vector A x i ^ 2) := by
      rw [Pi.smul_apply, smul_eq_mul]; ring
    have hs2 (i : Fin n) : 3 * ((t • vector A x) i * x i) = t * (3 * (vector A x i * x i)) := by
      rw [Pi.smul_apply, smul_eq_mul]; ring
    simp only [sectionForm, hs1, hs2, ← Finset.mul_sum]
    unfold d v w diagTerm
    simp only [← Finset.mul_sum, mul_assoc]
  have hi := section_test hm hK s H t
  have hsum : IntegrableOn (fun x => C * d x + t^2 * v x) S :=
    (hd.const_mul _).add (hv.const_mul _)
  change 0 ≤ ∫ x in S, sectionForm C s (t • vector A x) x at hi
  simp_rw [he] at hi
  rw [integral_sub hsum (hw.const_mul _), integral_add (hd.const_mul _) (hv.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  have ht : 2*t * avg S w ≤ C * avg S d + t^2 * avg S v := by
    unfold avg
    linarith only [mul_nonneg hi (show 0 ≤ ((2 : ℝ)^n)⁻¹ by positivity)]
  have hh : avg S v ≤ (fraction S + frob H) * block H s := avg_sq_vector hs s
  have hu : avg S w = block H s := avg_cross hs s
  rw [hu] at ht
  unfold d at ht
  rw [avg_diag hs] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hh (sq_nonneg t)) _)

theorem cut_bound {C : ℝ} (hm : SectionMean C) (hK : Body K) (s : Fin n → Bool) :
    let S := Q n \ K
    let H := score S
    block H s ^ 2 ≤ block H s * (fraction S + frob H) *
      (C * ((∑ i, if s i = false then H i i else 0) + (C+1) * fraction S)) := by
  let S := Q n \ K
  let H := score S
  let D := fraction S + frob H
  let b := block H s
  let R := C * ((∑ i, if s i = false then H i i else 0) + (C+1) * fraction S)
  change b ^ 2 ≤ b * D * R
  have hb : 0 ≤ b := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split <;> positivity
  have hB : b ≤ frob H ^ 2 := by
    rw [frob_sq]
    unfold b block
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split <;> simp [sq_nonneg]
  rcases hb.eq_or_lt with h|h
  · simp [← h]
  have hp : 0 < frob H := lt_of_le_of_ne (Real.sqrt_nonneg _)
    (by intro he; rw [← he] at hB; linarith)
  have hd : 0 < D := add_pos_of_nonneg_of_pos (by unfold fraction; positivity) hp
  have ht : 2 * D⁻¹ * b ≤ R + D⁻¹ ^ 2 * (D * b) := tested_bound hm hK s D⁻¹
  have hu := mul_le_mul_of_nonneg_left ht hd.le
  have hr : b ≤ D * R := by
    field_simp at hu
    linarith
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hr hb

def NegativeParts (C : ℝ) : Prop :=
  ∀ {m : ℕ} (L : Set (V m)), Body L →
    (∑ i, max 0 (-score (Q m \ L) i i)) ≤ C * fraction (Q m \ L)

theorem sections_from_mean {p : Params} (hn : NegativeParts p.C) (hm : SectionMean p.C) :
    p.Sections := by
  intro m L hL hv _
  rw [← missing_fraction hL hv]
  exact ⟨hn L hL, cut_bound hm hL⟩

end Match
end Diagonal

