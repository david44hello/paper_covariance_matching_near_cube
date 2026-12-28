-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.Basic
public import Diagonal.StripModel
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace StripProof
variable {n : ℕ} {i j : Fin n} {f : Density n} {p : ℝ}

/-- The strip saturates the imposed density ceiling. Thus no distance is lost
by projecting onto the active pair. -/
theorem peak_strip_tv (hf : IsLaw f) (hk : Peak f p) (hp : 0 < p) (hp' : p < 1)
    (hij : i ≠ j) (s : Bool) :
    tv f (uniform (strip p i j s)) = 1 - ∫ x in strip p i j s, f x := by
  have hd := strip_body hp hp' i j s
  have h : (fun x => min (f x) (uniform (strip p i j s) x)) =ᵐ[volume]
      (strip p i j s).indicator f := by
    filter_upwards [hk] with x hx
    by_cases hmem : x ∈ strip p i j s
    · rw [uniform, indicator_of_mem hmem, indicator_of_mem hmem, min_eq_left]
      rw [(model hp hp' hij s).1]
      rw [cube_eq_on hmem.1] at hx
      exact hx.trans_eq (by field_simp)
    · rw [uniform, indicator_of_notMem hmem, indicator_of_notMem hmem, min_eq_right (hf.nonneg x)]
  rw [tv_overlap hf hd.isLaw, integral_congr_ae h, integral_indicator hd.1.measurableSet]

theorem peak_strip_deficiency (hf : IsLaw f) (hk : Peak f p) (hp : 0 < p) (hp' : p < 1)
    (hij : i ≠ j) (s : Bool) :
    p * tv f (uniform (strip p i j s)) =
      ∫ x in strip p i j s, cube n x - p * f x := by
  have hd := strip_body hp hp' i j s
  have he : (∫ x in strip p i j s, cube n x) = p := by
    rw [setIntegral_congr_fun hd.1.measurableSet (g := fun _ => ((2 : ℝ)^n)⁻¹)
      (fun _ hx => cube_eq_on hx.1), setIntegral_const, smul_eq_mul,
      (model hp hp' hij s).1]
    field_simp
  rw [peak_strip_tv hf hk hp hp' hij s,
    integral_sub (cube_isLaw n).integrable.integrableOn (hf.integrable.const_mul p).integrableOn,
    he, integral_const_mul]
  ring

def pairVar (f : Density n) (i j : Fin n) (s : Bool) : ℝ :=
  ∫ x, (((x-mean f) i + orient s ((x-mean f) j))/2)^2 * f x

lemma box_moment (hf : IsLaw f) (ho : OnCube f) {g : Density n} (hc : Continuous g) :
    Integrable (fun x => g x * f x) := by
  have hi := IntegrableOn.continuousOn_mul hc.continuousOn hf.integrable.integrableOn
    (box_compact n)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by rw [ho x hx, mul_zero]


/-- Variance of a signed half-sum in the covariance convention of §9. -/
theorem pairVar_cov (hf : IsLaw f) (ho : OnCube f) (i j : Fin n) (s : Bool) :
    pairVar f i j s = (cov f i i + cov f j j +
      2 * (if s then cov f i j else -cov f i j)) / 4 := by
  let m := fun a b x => (x-mean f) a * (x-mean f) b * f x
  have hm (a b) : Integrable (m a b) := by
    apply box_moment hf ho
    fun_prop
  have he : ∀ x, (((x-mean f) i + orient s ((x-mean f) j))/2)^2 * f x =
      (m i i x + m j j x + (if s then 2 else -2) * m i j x) / 4 := by
    intro x
    cases s <;> simp [m, orient] <;> ring
  simp_rw [pairVar, he]
  have hsum : Integrable (fun x => m i i x + m j j x) := (hm i i).add (hm j j)
  rw [integral_div, integral_add hsum
    ((hm i j).const_mul _), integral_add (hm i i) (hm j j), integral_const_mul]
  cases s <;> simp [cov, m]

end StripProof
end Diagonal
