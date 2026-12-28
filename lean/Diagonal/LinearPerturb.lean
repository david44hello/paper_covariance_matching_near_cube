-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.LinearCharge
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal

namespace Linear
variable {n : ℕ}

/-! Elementary estimates in cube probability. A relative density F
stands for F times the Lebesgue density cube n. -/

def relative (F : Density n) : Density n := fun x => F x * cube n x
def square (F : Density n) := moment (fun x => F x ^ 2) (cube n)
def deviation (F : Density n) := square (fun x => F x - 1)

variable {F G p : Density n}

lemma rel_int (h : Continuous F) : Integrable (relative F) :=
  continuous_int h (cube_isLaw n).integrable (cube_off n)

lemma rel_off (F : Density n) : OnCube (relative F) := by
  intro x hx
  simp [relative, cube_off n x hx]

lemma sq_int (F : Density n) (h : Integrable (relative (fun x => F x ^ 2))) :
    Integrable (fun x => F x ^ 2 * cube n x) := h

lemma cube_cauchy (hf : Integrable (relative (fun x => F x ^ 2)))
    (hg : Integrable (relative (fun x => G x ^ 2)))
    (hi : Integrable (fun x => G x * relative F x)) (h1 : square G ≤ 1) :
    moment G (relative F) ^ 2 ≤ square F := by
  let a := moment G (relative F)
  have h := integral_mono (hi.const_mul (2*a))
    (show Integrable (fun x => F x ^ 2 * cube n x + a^2 * (G x ^ 2 * cube n x)) from
      (sq_int F hf).add ((sq_int G hg).const_mul (a ^ 2))) (by
        intro x
        change 2 * a * (G x * (F x * cube n x)) ≤ _
        linarith [mul_nonneg (sq_nonneg (F x - a * G x)) ((cube_isLaw n).nonneg x)])
  rw [integral_const_mul, integral_add (sq_int F hf) ((sq_int G hg).const_mul _),
      integral_const_mul] at h
  change 2 * a * a ≤ square F + a^2 * square G at h
  change a^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]

lemma square_one (n : ℕ) : square (fun _ : V n => 1) = 1 := by
  simpa [square, moment] using (cube_isLaw n).mass

lemma square_dot {u : V n} (hu : dot u u = 1) : square (dot u) ≤ 1 := by
  unfold square moment
  simp only [pow_two, mul_assoc]
  rw [cube_prod (cube_isLaw n), hu]
  norm_num

lemma dot_cont (u : V n) : Continuous (dot u) := by unfold dot; fun_prop

lemma relative_L1 (hf : Integrable (relative F))
    (hi : Integrable (relative (fun x => F x ^ 2))) :
    (∫ x, |relative F x|) ^ 2 ≤ square F := by
  have he : (fun x => |relative F x|) = relative (fun x => |F x|) := by
    ext x
    rw [relative, abs_mul, abs_of_nonneg ((cube_isLaw n).nonneg x)]
    rfl
  have hs := cube_cauchy (F := fun x => |F x|) (G := fun _ => 1)
    (by simpa only [sq_abs] using hi)
    (rel_int (by fun_prop))
    (by simpa only [one_mul, ← he] using hf.abs) (square_one n).le
  rw [he]
  simpa only [square, moment, one_mul, sq_abs] using hs

lemma rel_diff (F : Density n) :
    (fun x => relative F x - cube n x) = relative (fun x => F x - 1) := by
  ext x
  simp [relative, sub_mul]

lemma rel_close (hf : Integrable (relative F))
    (hi : Integrable (relative (fun x => (F x - 1) ^ 2))) :
    (∫ x, |relative F x - cube n x|) ^ 2 ≤ deviation F := by
  have h := relative_L1 (F := fun x => F x - 1)
    (by rw [← rel_diff]; exact hf.sub (cube_isLaw n).integrable) hi
  rw [← rel_diff] at h
  exact h

lemma rel_proj (hf : Integrable (relative F))
    (hi : Integrable (relative (fun x => (F x - 1) ^ 2)))
    {u : V n} (hu : dot u u = 1) :
    proj u (relative F) ^ 2 ≤ deviation F := by
  have h := cube_cauchy (F := fun x => F x - 1) (G := dot u) hi
    (rel_int (by have := dot_cont u; fun_prop)) (continuous_int (dot_cont u)
      (by rw [← rel_diff]; exact hf.sub (cube_isLaw n).integrable)
      (rel_off _)) (square_dot hu)
  unfold moment at h
  rw [← rel_diff] at h
  simp only [mul_sub] at h
  rw [integral_sub (dot_int hf (rel_off _) u)
    (dot_int (cube_isLaw n).integrable (cube_off n) u), cube_dot (cube_isLaw n),
    sub_zero, ← proj_eq hf (rel_off _)] at h
  exact h



lemma cov_raw (hp : IsLaw p) (hc : OnCube p) (i j : Fin n) :
    cov p i j = (∫ x, (x i * x j) * p x) - mean p i * mean p j := by
  have hi := coord_int hp.integrable hc i
  have hj := coord_int hp.integrable hc j
  have hij : Integrable (fun x => (x i * x j) * p x) := by
    simp_rw [mul_assoc]
    exact coord_int hj (by intro x hx; simp [hc x hx]) i
  change (∫ x, (x i - mean p i) * (x j - mean p j) * p x) = _
  have he : (fun x : V n => (x i - mean p i) * (x j - mean p j) * p x) =
      fun x => (x i * x j) * p x - mean p i * (x j * p x) -
        mean p j * (x i * p x) + (mean p i * mean p j) * p x := by
    ext; ring
  rw [he, integral_add ((hij.sub' (hj.const_mul _)).sub' (hi.const_mul _))
    (hp.integrable.const_mul _), integral_sub (hij.sub' (hj.const_mul _)) (hi.const_mul _),
    integral_sub hij (hj.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    hp.mass]
  unfold mean
  ring

lemma bounded_diff {q g : Density n} (hp : Integrable p) (hq : Integrable q)
    (hpc : OnCube p) (hqc : OnCube q) (hg : Continuous g)
    (hb : ∀ x ∈ Q n, |g x| ≤ 1) :
    |moment g p - moment g q| ≤ ∫ x, |p x - q x| := by
  unfold moment
  have hi := continuous_int hg hp hpc
  have hj := continuous_int hg hq hqc
  rw [← integral_sub hi hj]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (hi.sub' hj).abs (hp.sub' hq).abs
  intro x
  simp only [← mul_sub, abs_mul]
  by_cases hx : x ∈ Q n
  · exact mul_le_of_le_one_left (abs_nonneg _) (hb x hx)
  · simp [hpc x hx, hqc x hx]

lemma pair_of_close (hp : IsLaw p) (hc : OnCube p)
    (he : (∫ x, |p x - cube n x|) ≤ 1/16) : Pair p (1/2) := by
  have hh (i : Fin n) : |mean p i| ≤ 1/16 := by
    have h := (bounded_diff hp.integrable (cube_isLaw n).integrable hc (cube_off n)
      (continuous_apply i) (fun _ hx => hx i)).trans he
    change |mean p i - mean (cube n) i| ≤ _ at h
    rwa [cube_first, sub_zero] at h
  have hh' (i j : Fin n) : |cov p i j - (if i = j then 1/3 else 0)| ≤ 1/12 := by
    have h := (bounded_diff hp.integrable (cube_isLaw n).integrable hc (cube_off n)
      ((continuous_apply i).mul (continuous_apply j)) (by
        intro x hx
        change |x i * x j| ≤ 1
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (hx j))).trans he
    change |(∫ x, x i * x j * p x) - (∫ x, x i * x j * cube n x)| ≤ _ at h
    rw [cube_second] at h
    have ht := mul_le_mul (hh i) (hh j) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht
    rw [cov_raw hp hc, abs_le]
    constructor <;> linarith [abs_le.mp h, abs_le.mp ht]
  have hd (i : Fin n) : 1/4 ≤ cov p i i := by
    have hi := hh' i i
    simp only [↓reduceIte, abs_le] at hi
    linarith
  intro i j hij
  have hij' := hh' i j
  simp only [ite_eq_right hij, sub_zero] at hij'
  have h : 1/4 ≤ Real.sqrt (cov p i i * cov p j j) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul (hd i) (hd j) (by norm_num) (by linarith [hd i]))
  linarith


lemma mass_close (hp : Integrable p) (he : (∫ x, |p x - cube n x|) ≤ 1/64) :
    |mass p - 1| ≤ 1/64 := by
  unfold mass
  nth_rw 1 [← (cube_isLaw n).mass]
  rw [← integral_sub hp (cube_isLaw n).integrable]
  exact abs_integral_le_integral_abs.trans he

lemma good_of_close (hp : Integrable p) (hc : OnCube p)
    (hl : 0 < mass p → IsLaw (normalized p))
    (he : (∫ x, |p x - cube n x|) ≤ 1/64) : Good p := by
  have h := mass_close hp he
  have h' := abs_le.mp h
  have hm : 0 < mass p := by linarith
  have ho : OnCube (normalized p) := by
    intro x hx
    simp [normalized, hc x hx]
  refine ⟨by linarith, by linarith, hl hm, ho, pair_of_close (hl hm) ho ?_⟩
  let g := normalized p
  have hgi : Integrable g := (hl hm).integrable
  have h1 := (hp.sub' (cube_isLaw n).integrable).abs
  have h2 := hgi.const_mul |mass p - 1|
  have ht : Integrable (fun x => |p x - cube n x| + |mass p - 1| * g x) := h1.add h2
  apply (integral_mono (hgi.sub' (cube_isLaw n).integrable).abs ht ?_).trans
  · rw [integral_add h1 h2, integral_const_mul, show (∫ x, g x) = 1 from (hl hm).mass]
    linarith
  · intro x
    have hx : p x = mass p * g x := (mul_div_cancel₀ _ hm.ne').symm
    have hv : g x - cube n x = (p x - cube n x) - (mass p - 1) * g x := by
      rw [hx]; ring
    change |g x - cube n x| ≤ _
    rw [hv]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ g x from (hl hm).nonneg x)]

lemma rel_good (hf : Integrable (relative F))
    (hi : Integrable (relative (fun x => (F x - 1) ^ 2)))
    (hl : 0 < mass (relative F) → IsLaw (normalized (relative F)))
    (he : deviation F ≤ (1/64)^2) : Good (relative F) :=
  good_of_close hf (rel_off _) hl
    (le_of_sq_le_sq ((rel_close hf hi).trans he) (by norm_num))

lemma rel_mean (hf : Good (relative F))
    (hi : Integrable (relative (fun x => (F x - 1) ^ 2)))
    {b : ℝ} (hb : 0 ≤ b) (he : deviation F ≤ (b / 2)^2) :
    meanNorm (normalized (relative F)) ≤ b := by
  rw [← len_mean]
  apply len_le_of_unit _ hb
  intro u hu
  have hv : |proj u (relative F)| ≤ b / 2 :=
    le_of_sq_le_sq (by rw [sq_abs]; exact (rel_proj hf.int hi hu).trans he) (by positivity)
  rw [hf.project, abs_mul, abs_of_pos hf.pos] at hv
  change |proj u (normalized (relative F))| ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hf.lower (abs_nonneg (proj u (normalized (relative F))))]

end Linear
end Diagonal
