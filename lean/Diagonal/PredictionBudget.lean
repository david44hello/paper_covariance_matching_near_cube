-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Predictable
public import Diagonal.PredictionGram

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Diagonal.Prediction
variable {n : ℕ} {μ : Measure (V n)} {L : ℝ}

/-- A probability measure dominated by exp(L) times cube probability has this property. -/
structure Budget (μ : Measure (V n)) (L : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Q n
  exp : ∀ F : Density n, Continuous F →
    (∫ x, Real.exp (F x) * cube n x) ≤ 1 → (∫ x, F x ∂μ) ≤ L

theorem Budget.integrable (h : Budget μ L) {F : Density n} (hc : Continuous F) : Integrable F μ := by
  let := h.prob
  obtain ⟨C,hC⟩ := (Q_body _).1.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hc.aestronglyMeasurable
    (h.support.mono fun x hx => hC x hx)

theorem Budget.coord_lp (h : Budget μ L) (i : Fin n) :
    MemLp (fun x : V n => x i) 2 μ := by
  let := h.prob
  exact MemLp.of_bound (continuous_apply _).aestronglyMeasurable 1
    (h.support.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx i)

def Budget.X (h : Budget μ L) (i : Fin n) : Lp ℝ 2 μ := (h.coord_lp i).toLp (fun x : V n => x i)

theorem Budget.coords (h : Budget μ L) (i : Fin n) : h.X i =ᵐ[μ] (fun x : V n => x i) :=
  (h.coord_lp i).coeFn_toLp

theorem Budget.predicts (h : Budget μ L) (a : Coeff n) (i : Fin n) :
    fitted h.X a i =ᵐ[μ] forecast a i := by
  have he (j : Past i) : (a i j • h.X j.val : Lp ℝ 2 μ) =ᵐ[μ] (fun x : V n => a i j * x j.val) := by
    filter_upwards [Lp.coeFn_smul (a i j) (h.X j.val),h.coords j.val] with x hx hy
    simp only [hx,Pi.smul_apply,smul_eq_mul,hy]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Past i => a i j • h.X j.val),
    ae_all_iff.mpr he] with x hx hy
  rw [fitted,hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hy j

theorem eval_inner {X Y : Lp ℝ 2 μ} {f g : Density n} (hx : X =ᵐ[μ] f) (hy : Y =ᵐ[μ] g) :
    (∫ x, f x * g x ∂μ) = ⟪X,Y⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with x hx hy
  simp only [hx,hy,Real.inner_apply]

theorem eval_sq {X : Lp ℝ 2 μ} {f : Density n} (hx : X =ᵐ[μ] f) :
    (∫ x, f x ^ 2 ∂μ) = ‖X‖^2 := by
  simp_rw [sq]
  rw [eval_inner hx hx,real_inner_self_eq_norm_sq,pow_two]

theorem Budget.unit (h : Budget μ L) (i : Fin n) : ‖h.X i‖^2 ≤ 1 := by
  let := h.prob
  rw [← eval_sq (h.coords i)]
  refine (integral_mono_ae (h.integrable (by fun_prop)) (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
  filter_upwards [h.support] with x hx
  nlinarith [hx i,abs_nonneg (x i),sq_abs (x i)]

theorem Budget.prediction_cost (h : Budget μ L) {a : Coeff n} (ho : Orthogonal h.X a) :
    (3/2:ℝ) * (∑ i, ‖fitted h.X a i‖^2) ≤ L := by
  have ht := h.exp (fun x => ∑ i, bet a i x) (continuous_finsetSum _ fun i _ => bet_cont a i)
    (wealth_le a Finset.univ)
  rw [integral_finsetSum _ (fun i _ => h.integrable (bet_cont a i))] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := forecast_cont a i
  have h1 := h.integrable (F := fun x => x i * forecast a i x) (by fun_prop)
  have h2 := h.integrable (F := fun x => forecast a i x ^ 2) (by fun_prop)
  unfold bet
  rw [integral_sub (h1.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul,
    eval_inner (h.coords i) (h.predicts a i),eval_sq (h.predicts a i),ho.self]
  ring

end Diagonal.Prediction
