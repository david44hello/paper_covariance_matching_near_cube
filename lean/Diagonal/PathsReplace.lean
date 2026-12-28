-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsScalar
public import Diagonal.PathsSharp
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}

/-- Unnormalized Lebesgue profile for a bounded scalar test. -/
def profile (f : Density (n+1)) (i : Fin (n+1)) (v : V n) (h : ℝ → ℝ) (t : ℝ) :=
  ∫ y, h (L v y) * sectionAt f i t y

def avg (f : Density n) (v : V n) (h : ℝ → ℝ) := ∫ x, h (L v x) * f x

def embed (i : Fin (n+1)) (v : V n) : V (n+1) := i.insertNth 0 v

@[simp] theorem embed_L (i : Fin (n+1)) (v : V n) (t : ℝ) (y : V n) :
    L (embed i v) (i.insertNth t y) = L v y := by simp [L_split,embed]

theorem N_sq (v : V n) : N v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem embed_N (i : Fin (n+1)) (v : V n) : N (embed i v) = N v := by
  unfold N
  rw [Fin.sum_univ_succAbove _ i]
  simp [embed]

theorem compact_int {f : Density n} (hf : IsLaw f) (ho : OnCube f)
    {W : Density n} (hW : Continuous W) : Integrable (fun x => W x * f x) := by
  obtain ⟨u,_,hu⟩ := (Q_body n).1.exists_isMaxOn
    (show (Q n).Nonempty from ⟨0,fun _ => by simp⟩) hW.abs.continuousOn
  refine (hf.integrable.const_mul |W u|).mono'
    (hW.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q n
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg _)]
    exact mul_le_mul_of_nonneg_right (hu hx) (hf.nonneg _)
  simp [ho x hx]

variable {f : Density (n+1)} {K : ℝ}

theorem profile_eval (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1)) (v : V n)
    {h : ℝ → ℝ} (hh : Continuous h) :
    Eval (profile f i v h) (avg f (embed i v) h) := by
  let F := fun x => h (L (embed i v) x) * f x
  have hi : Integrable F := compact_int hf ho (by unfold L; fun_prop)
  have he : (fun t => ∫ y, sectionAt F i t y) = profile f i v h := by
    ext t
    simp [F,profile,sectionAt]
  rw [← he]
  exact ⟨((split_integrable_iff F i).mpr hi).integral_prod_left,(integrate_split hi i).symm⟩

def deviation (f : Density (n+1)) (i : Fin (n+1)) (v : V n) (h : ℝ → ℝ) (t : ℝ) :=
  profile f i v h t - avg f (embed i v) h * line t

/-- The bounded Lipschitz information needed from the path argument.
The same row bounds work for every test and every transverse direction. -/
def Oscillation (f : Density (n+1)) (d : V (n+1)) : Prop :=
  ∀ i, 0 ≤ d i ∧ ∀ (v : V n), N v ≤ 6 → ∀ K : ℝ, 0 < K → ∀ h, Test K h →
    (∫ t, |deviation f i v h t|) ≤ K * d i ∧
    ∀ t : ℝ, |t| ≤ 1/2 → |deviation f i v h t| ≤ K * d i

theorem exp_diff {a t : ℝ} (ha : |a| ≤ 6) (ht : |t| ≤ 1) :
    |Real.exp (a*t) - 1| ≤ Real.exp 6 * |a| := by
  have h1 := mul_le_of_le_one_right (abs_nonneg a) ht
  rw [← abs_mul] at h1
  have h2 : Real.exp (a*t) ≤ Real.exp 6 :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (h1.trans ha))
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a*t))) (Real.exp_nonneg (a*t))
  rw [← Real.exp_add,add_neg_cancel, Real.exp_zero] at h3
  rw [abs_le]
  constructor
  · linarith only [Real.add_one_le_exp (a*t),(abs_le.mp h1).1,
      mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 6)) (abs_nonneg a)]
  linarith only [h3,mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (Real.exp_nonneg (a*t)),
    mul_le_mul_of_nonneg_right h2 (abs_nonneg a)]


theorem avg_le {g : Density n} (hg : IsLaw g) (ho : OnCube g)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (h : ∀ x, u x ≤ v x)
    (w : V n) : avg g w u ≤ avg g w v := by
  exact integral_mono (compact_int hg ho (by unfold L; fun_prop))
    (compact_int hg ho (by unfold L; fun_prop))
    (fun x => mul_le_mul_of_nonneg_right (h _) (hg.nonneg x))

theorem line_exp_int (a : ℝ) : Integrable (fun t => Real.exp (a*t) * line t) := by
  have he : (fun t => Real.exp (a*t) * line t) =
      (Icc (-1 : ℝ) 1).indicator (fun t => Real.exp (a*t) * (1/2)) := by
    ext t
    simp [line,indicator,abs_le,mul_ite]
  rw [he]
  exact (show Continuous (fun t : ℝ => Real.exp (a*t) * (1/2)) by
    fun_prop).integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem replace_one (hf : IsLaw f) (ho : OnCube f) (hK : 0 < K)
    {d : V (n+1)} (hd : Oscillation f d) (i : Fin (n+1)) {v : V n} (hv : N v ≤ 6)
    {a : ℝ} (ha : |a| ≤ 6) :
    avg f (i.insertNth a v) (cap K) ≤
      Real.exp (a^2/6) * avg f (embed i v) (cap K) + Real.exp 6 * |a| * (K*d i) := by
  let b := avg f (embed i v) (weight K)
  let c := avg f (embed i v) (cap K)
  let D := deviation f i v (weight K)
  have hc := (cap_test hK).1
  have hw := (weight_test hK).1
  have hP : Eval (profile f i v (weight K)) b := profile_eval hf ho i v hw
  have hQ : Eval (profile f i v (cap K)) c := profile_eval hf ho i v hc
  have hD : Integrable D := hP.1.sub (line_integrable.const_mul b)
  let E := ∫ t, Real.exp (a*t) * line t
  have hE : Eval (fun t => Real.exp (a*t) * line t) E := ⟨line_exp_int a,rfl⟩
  have h0 : Eval line 1 := ⟨line_integrable,line_mass⟩
  have hA : Eval (fun t => |D t|) (∫ t, |D t|) := ⟨hD.abs,rfl⟩
  have hR := ((hQ.add (hE.mul b)).add (h0.mul (-b))).add (hA.mul (Real.exp 6 * |a|))
  let F := fun x => cap K (L (i.insertNth a v) x) * f x
  have hF : Integrable F := compact_int hf ho (by unfold L; fun_prop)
  have hb : 0 ≤ b := integral_nonneg fun x => mul_nonneg (weight_bound hK _).1 (hf.nonneg _)
  have hbc : b ≤ c := avg_le hf ho hw hc (fun x => (weight_bound hK x).2) _
  have he : avg f (i.insertNth a v) (cap K) ≤
      c + b * E + -b * 1 + Real.exp 6 * |a| * (∫ t, |D t|) := by
    change (∫ x, F x) ≤ _
    rw [integrate_split hF i, ← hR.2]
    apply integral_mono_ae ((split_integrable_iff F i).mpr hF).integral_prod_left hR.1
    have hG (h : ℝ → ℝ) (hh : Continuous h) :
        ∀ᵐ t, Integrable (fun y => h (L v y) * sectionAt f i t y) := by
      have hg := compact_int hf ho (W := fun x => h (L (embed i v) x)) (by unfold L; fun_prop)
      simpa only [sectionAt,embed_L] using
        ((split_integrable_iff _ i).mpr hg).prod_right_ae
    filter_upwards [((split_integrable_iff _ i).mpr hF).prod_right_ae, hG _ hc, hG _ hw]
      with t ht h1 h2
    by_cases ht' : |t| ≤ 1
    · have hi : (∫ y, sectionAt F i t y) ≤ profile f i v (cap K) t +
          (Real.exp (a*t)-1) * profile f i v (weight K) t := by
        unfold profile
        rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
        apply integral_mono ht (h1.add (h2.const_mul _))
        intro y
        simp only [Pi.add_apply,F,sectionAt,L_split,Fin.insertNth_apply_same,Fin.removeNth_insertNth]
        rw [add_comm (a*t),← mul_assoc (Real.exp (a*t)-1),← add_mul]
        exact mul_le_mul_of_nonneg_right (cap_step hK _ _) (hf.nonneg _)
      refine hi.trans ?_
      have hh := (le_abs_self ((Real.exp (a*t)-1)*D t)).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (exp_diff ha ht') (abs_nonneg _)))
      change _ ≤ _ + b * _ + -b * _ + _
      unfold D deviation at *
      unfold b at *
      linarith only [hh]
    have hz : ∀ y, f (i.insertNth t y) = 0 := fun y => ho _ (fun hx => ht' (by simpa using hx i))
    simp [F,profile,sectionAt,D,deviation,hz,line,ht']
  have hde : (∫ t, |D t|) ≤ K*d i := ((hd i).2 v hv _ hK _ (weight_test hK)).1
  have hm : E ≤ Real.exp (a^2/6) := line_mgf a
  have hg := Real.one_le_exp (show 0 ≤ a^2/6 by positivity)
  change _ ≤ _ * c + _
  linarith only [he,mul_le_mul_of_nonneg_left hde (show 0 ≤ Real.exp 6 * |a| by positivity),
    mul_le_mul_of_nonneg_left hm hb, mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hbc)]

end Diagonal.Paths
