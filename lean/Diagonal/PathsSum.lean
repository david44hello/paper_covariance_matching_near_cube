-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Defs
public import Diagonal.PathsErrors
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Diagonal.Paths
open Affinity
variable {n : ℕ}
open Transport
variable {f : Density (n+1)} {s e C K : ℝ} {i : Fin (n+1)}

namespace Row
variable (D : Row f i s e)

theorem bound_int (hs : 1 ≤ s) (hC : 1 ≤ C) :
    Integrable (fun t => line t * D.bound C t) ∧
      (∫ t, line t * D.bound C t) ≤ D.budget C := by
  have h0 : Eval line 1 := ⟨line_integrable,line_mass⟩
  have h1 : Eval (fun t => line t * D.r t) (∫ t, line t * D.r t) := ⟨D.integrable,rfl⟩
  have he := (((h1.add (h0.mul e)).mul ((C+21)*s)).add (h0.mul (N D.slope))).mul 20
  have ha : Eval (fun t => line t * D.bound C t)
      (20*((C+21)*s*((∫ t, line t * D.r t) + e) + N D.slope)) := by
    convert he using 1
    · ext t
      unfold bound
      ring
    ring
  refine ⟨ha.1,ha.2.le.trans ?_⟩
  unfold budget
  have := D.size
  have h : 0 ≤ s := by linarith
  have h' : 0 ≤ C := by linarith
  gcongr

theorem off (hf : IsLaw f) (ho : OnCube f) (i : Fin (n+1))
    {t : ℝ} (ht : ¬ |t| ≤ 1) (v : V n) (H : ℝ → ℝ) :
    profile f i v H t = 0 := by
  have he : ∀ y, sectionAt f i t y = 0 :=
    fun _ => ho _ (fun hy => ht (by simpa using hy i))
  simp [profile,he]

theorem integrated (hs : 1 ≤ s) (hC : 1 ≤ C) (h : Chords D C)
    {v : V n} (hv : N v ≤ 6) (hk : 0 < K) {H : ℝ → ℝ} (hh : Test K H)
    (hf : IsLaw f) (ho : OnCube f) :
    (∫ t, |deviation f i v H t|) ≤ K*(2*D.budget C) ∧
    ∀ t : ℝ, |t| ≤ 1/2 → |deviation f i v H t| ≤ K*(2*D.budget C) := by
  let b := D.value 0 (fun y => H (L v y))
  let a := avg f (embed i v) H
  let G := fun t => profile f i v H t - line t * b
  have he := profile_eval hf ho i v hh.1
  have hi : Integrable G := he.1.sub (line_integrable.mul_const b)
  have hj : (∫ t, |G t|) ≤ K * D.budget C := by
    have ht := D.bound_int hs hC
    refine (integral_mono_ae hi.abs (ht.1.const_mul K) ?_).trans ?_
    · filter_upwards [volume.ae_ne (1:ℝ), volume.ae_ne (-1:ℝ)] with t ha hb
      by_cases ht : |t| ≤ 1
      · have ht' : |t| < 1 :=
          abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp ht).1 hb.symm,lt_of_le_of_ne (abs_le.mp ht).2 ha⟩
        exact D.row_test hs hC h hv hk hh hf ho ht'
      simp [G,line,ht,off hf ho i ht]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht.2 hk.le
  have hab : |a-b| ≤ K * D.budget C := by
    have hw : (∫ t, G t) = a-b := by
      unfold G a
      rw [integral_sub he.1 (line_integrable.mul_const b),integral_mul_const,line_mass,one_mul,he.2]
    rw [← hw,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [Real.norm_eq_abs] using hj
  have hpos (t) : 0 ≤ line t := by unfold line; split <;> norm_num
  have hle (t) : |deviation f i v H t| ≤ |G t| + line t * (K * D.budget C) := by
    have heq : deviation f i v H t = G t - line t * (a-b) := by
      unfold deviation G a
      ring
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg (hpos _)]
    exact mul_le_mul_of_nonneg_left hab (hpos _)
  constructor
  · have hi' : Integrable (deviation f i v H) := he.1.sub (line_integrable.const_mul a)
    have hc := line_integrable.mul_const (K * D.budget C)
    refine (integral_mono hi'.abs (hi.abs.add hc) hle).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi.abs hc,integral_mul_const,line_mass]
    linarith only [hj]
  intro t ht
  refine (hle t).trans ?_
  have hb : D.bound C t ≤ D.budget C := by
    have hs' : 0 ≤ s := by linarith
    have hc : 0 ≤ C := by linarith
    unfold bound budget
    have := D.inner t ht
    gcongr
  have hg : |G t| ≤ K*(line t * D.bound C t) :=
    D.row_test hs hC h hv hk hh hf ho (by linarith)
  rw [line,if_pos (show |t| ≤ 1 by linarith)] at hg ⊢
  linarith only [hg,mul_le_mul_of_nonneg_left hb hk.le,hab,abs_nonneg (a-b)]

end Row

end Diagonal.Paths
