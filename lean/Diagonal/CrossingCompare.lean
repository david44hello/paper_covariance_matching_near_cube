-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.CrossingIdentity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal.Transition.Crossing
open Envelope Matrix
variable {n k : ℕ}

open CapOrder
open LogConcaveEntropy278.Affine (mat)

variable {a t : ℕ → ℝ} {A : Basis} {f : Family} {b : ℝ}

theorem cost_eq (ha : Transition.small a) (h : TwoCapFamily a t A f) :
    ∀ᶠ n in atTop, Envelope.cost (f n) (A n) =
      2 * a n + |Real.sqrt (Real.exp (2 * Real.log (1 - a n) - G (f n))) - 1| := by
  filter_upwards [h,ha.1,(cap_law h).2,maps h] with n hn hp hi hm
  have ht : tv (f n) (reference (A n)) = a n := by
    rw [hn.2.2.2.2,linear_image_density,reference_transform,Match.map_tv]
    exact tv_eq hn.1 hn.2.1
  have hv : normalizedCov (f n) (A n) = M n (t n) := by
    rw [normalizedCov, show (3:ℝ) • cov (f n) = 1 from hi.2.1,
      Matrix.mul_one,(Matrix.isHermitian_iff_isSymm.mp (root_pd hn.2.2.1).isHermitian).eq]
    exact root_square hn.2.2.2.1
  have he : (M n (t n)).det = Real.exp (2 * Real.log (1-a n) - G (f n)) := by
    rw [hm.2,gap_eq hn.1 hn.2.1 hp.2, sub_sub_cancel, Real.exp_log]
    exact ((caps_body _ hn.1).1.isLaw.cov_posDef.smul (by norm_num : (0:ℝ)<3)).det_pos
  rw [Envelope.cost,ht,hv,he]

theorem cost_zero (ha : Transition.small a) (h : TwoCapFamily a t A f) :
    Tendsto (fun n => Envelope.cost (f n) (A n)) atTop (𝓝 0) := by
  have ht := ha.2.const_sub 1
  rw [sub_zero] at ht
  have hg := ((ht.log one_ne_zero).const_mul 2).sub (gap_zero ha h)
  have hx := (Real.continuous_exp.tendsto _).comp hg
  have he := (ha.2.const_mul 2).add ((hx.sqrt.sub_const 1).abs)
  simp only [Function.comp_def,Real.log_one,mul_zero,Real.exp_zero,Real.sqrt_one,
    sub_self,abs_zero,add_zero] at he
  exact he.congr' ((cost_eq ha h).mono fun _ hi => hi.symm)

theorem survival_hit {g : Density n} (hg : IsLaw g) (hi : Isotropic g)
    (T O : Frame n) (ho : Orthogonal O) :
    |survival g O - hit T O| ≤ Envelope.cost g T := by
  have hh := escape_hit hg T (⟨O,(matched_iff hi O).mpr ho⟩ : Envelope.Choice g)
  have he := integral_add_compl (img_meas O) hg.integrable
  rw [hg.mass] at he
  unfold survival
  rw [eq_sub_of_add_eq he]
  exact hh

theorem identity_hit (ha : Transition.small a) (h : TwoCapFamily a t A f) (hb : 0 < b)
    (hr : Rates (Entries.r a t) (Entries.q a t) b) :
    Tendsto (fun n => hit (A n) (ident n)) atTop (𝓝 (Phi b)) := by
  apply ident_limit hb hr
  filter_upwards [h, Entries.eq_gram ha h] with n hn he
  refine ⟨root_pd hn.2.2.1, ?_⟩
  rw [root_square hn.2.2.2.1]
  exact he

theorem identity_survival (ha : Transition.small a) (h : TwoCapFamily a t A f) (hb : 0 < b)
    (hr : Rates (Entries.r a t) (Entries.q a t) b) :
    Tendsto (fun n => survival (f n) (ident n)) atTop (𝓝 (Phi b)) := by
  apply (identity_hit ha h hb hr).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (cost_zero ha h)
  filter_upwards [(cap_law h).2] with n hn
  rw [dist_comm,Real.dist_eq]
  exact survival_hit hn.1 hn.2.1 _ _ (ident_orth n)

end Diagonal.Transition.Crossing
