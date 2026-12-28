-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Diagonal.Attainment
public import Diagonal.Overshoot
public import Diagonal.TransitionRatio

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Diagonal

namespace Transition
variable {f : Family} {A : Basis} {b : ℝ} {u : ∀ n, V n}

theorem exists_near (hf : Regime f b) : ∃ A, Near f A := by
  obtain ⟨T,h,_⟩ := Envelope.near_reference hf
  refine ⟨fun n => (T n).symm, ?_⟩
  unfold Near ratio eta reframe
  simpa only [Match.tv_pull] using h

theorem near_law (hf : Regime f b) (ha : Near f A) :
    small (eta (reframe f A)) ∧
      (∀ᶠ n in atTop, IsLaw (reframe f A n) ∧ 0 < eta (reframe f A) n) := by
  have hs := CapScale.small_of_ratio (small_d hf) ha
  refine ⟨hs, ?_⟩
  filter_upwards [hf.1, hs.1] with n hn hx
  exact ⟨Match.map_law (A n) hn.1, hx.1⟩

theorem attains_of_escape (hu : ProfileClaim) (hb : initial b) (hf : Regime f b)
    (he : attains b (leastEscape f b)) : attains b (distance f b) := by
  apply (attainment_of_lower ((hu b hb).1 f hf).1 (escape_le hf) ?_).1
  intro ε hε
  exact (he.eventually_const_lt (sub_lt_self _ hε)).mono fun _ h => h.le

def missingError (g : Family) (u : ∀ n, V n) (n : ℕ) :=
  (1 - 3 * projVar (g n) (u n)) / (2 * entropyScale (eta g n)) - missingSecond (g n) (u n)

/-- Omitted second moments in near-minimizing coordinates. -/
def Moments : Prop := ∀ {b : ℝ} {f : Family}, initial b → Regime f b →
  ∀ A, Near f A → ∀ u : ∀ n, V n, (∀ᶠ n in atTop, Signed (u n)) →
    Tendsto (missingError (reframe f A) u) atTop (𝓝 0)

def Tails : Prop := ∀ {n : ℕ} (g : Density n), IsLaw g →
  0 < tv g (cube n) → tv g (cube n) < 1 → ∀ u, Signed u → subgaussianTail g u

theorem loss_iff (hm : Moments) (ht : Tails) (hb : initial b) (hf : Regime f b)
    (ha : Near f A) (hs : ∀ᶠ n in atTop, Signed (u n)) :
    diagonalLoss (reframe f A) u ↔ concentrated (reframe f A) u := by
  obtain ⟨hx,hg⟩ := near_law hf ha
  have htail : ∀ᶠ n in atTop, subgaussianTail (reframe f A n) (u n) := by
    filter_upwards [hx.1,hg,hs] with n hn hn' hs'
    exact ht _ hn'.1 hn.1 hn.2 _ hs'
  have hlim := overshoot hg htail hx.2
  rw [← concentration_iff hg hlim]
  have h := hm hb hf A ha u hs
  unfold missingError at h
  unfold diagonalLoss ratio
  constructor
  · intro hd
    simpa only [sub_sub_cancel, sub_zero] using hd.sub h
  · intro he
    simpa only [sub_add_cancel, zero_add] using h.add he

/-- The Gaussian tail improvement in a support-scale subsequence forbids
concentration. Express it using an eventual bound and a frequent exceptional
set, allowing the subsequence to depend on the coordinates. -/
def StrictTail : Prop :=
  ∀ {f : Family} {b : ℝ}, Regime f b → ∀ A, Near f A →
    ¬ moderate (fun n => d (f n)) →
    ∀ u : ∀ n, V n, (∀ᶠ n in atTop, Signed (u n)) →
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop,
        1/2 ≤ ∫ x in {x | normalizedProj (reframe f A n) (u n) x < 1-c},
          omitted (reframe f A n) x

theorem moderate_of_concentration (ht : StrictTail) (hf : Regime f b) (ha : Near f A)
    (hs : ∀ᶠ n in atTop, Signed (u n)) (h : concentrated (reframe f A) u) :
    moderate (fun n => d (f n)) := by
  by_contra hm
  obtain ⟨c,hc,hfreq⟩ := ht hf A ha hm u hs
  have he := (h c hc).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨n,hn,hbad,hlaw⟩ := (hfreq.and_eventually
    (he.and (near_law hf ha).2)).exists
  refine hbad.not_ge (hn.trans ?_)
  apply setIntegral_mono_set (omitted_int hlaw.1).integrableOn
    (ae_of_all _ (omitted_nonneg _))
  apply Eventually.of_forall
  intro x hx
  change normalizedProj _ _ x < 1 - c at hx
  rw [mem_ofPred_eq, lt_abs]
  right
  linarith

/-- The actual directions attaining the extremal loss in the forward
implication are supplied by spectral rigidity. In the converse the comparison
is with the corresponding examples in matched coordinates. -/
def SpectralDirection : Prop :=
  ∀ {f : Family} {b : ℝ}, initial b → Regime f b → attains b (distance f b) →
    ∀ A, Near f A → ∃ u : ∀ n, V n,
      (∀ᶠ n in atTop, Signed (u n)) ∧ diagonalLoss (reframe f A) u

def CompareCaps : Prop :=
  ∀ {f : Family} {b : ℝ}, initial b → Regime f b → ∀ A, Near f A →
    ∀ u : ∀ n, V n, (∀ᶠ n in atTop, Signed (u n)) → moderate (fun n => d (f n)) →
    diagonalLoss (reframe f A) u →
      ∃ (t : ℕ → ℝ) (U : Basis) (g : Family),
        TwoCapFamily (eta (reframe f A)) t U g ∧
        Tendsto (fun n => leastEscape f b n - leastEscape g b n) atTop (𝓝 0)

/-- The zero-parameter cap comparison for arbitrary moderate rates. -/
def ZeroModerate : Prop :=
  ∀ {a t : ℕ → ℝ} {U : Basis} {g : Family},
    small a → moderate a → Tendsto (fun n => scale n (a n)) atTop (𝓝 0) →
    TwoCapFamily a t U g → attains 0 (leastEscape g 0)

theorem loss_to_escape (ht : StrictTail) (hm : Moments) (htail : Tails)
    (hc : CompareCaps) (hz : ZeroModerate) (hp : OverlapClaim)
    (hb : initial b) (hf : Regime f b) (ha : Near f A)
    (hs : ∀ᶠ n in atTop, Signed (u n)) (hd : diagonalLoss (reframe f A) u) :
    attains b (leastEscape f b) := by
  have hx := moderate_of_concentration ht hf ha hs ((loss_iff hm htail hb hf ha hs).mp hd)
  obtain ⟨t,U,g,hg,hlim⟩ := hc hb hf A ha u hs hx hd
  have hs' := (near_law hf ha).1
  have hr := CapScale.scale_of_ratio (small_d hf) hf.2.2 ha
  have hmod := CapScale.moderate_of_ratio (small_d hf) hx ha
  have hcap : attains b (leastEscape g b) := by
    rcases hb with rfl | h
    · exact hz hs' hmod hr hg
    have hsurv := (hp _ t U g b hs' h.1 hr hg).1
    unfold attains leastEscape cost bound
    simp only [ite_eq_right h.1.ne']
    refine (hsurv.const_sub 1).congr' ?_
    filter_upwards [cap_symmetry hg] with n hn
    rw [survival_escape hn.1 hn.2.2,sub_sub_cancel]
  unfold attains at *
  simpa only [sub_add_cancel, zero_add] using hlim.add hcap

theorem rigidity (hu : ProfileClaim) (hm : Moments) (ht : Tails) (hst : StrictTail)
    (hd : SpectralDirection) (hc : CompareCaps) (hz : ZeroModerate) (hp : OverlapClaim) :
    RigidityClaim := by
  intro b hb f hf
  obtain ⟨A,ha⟩ := exists_near hf
  refine ⟨⟨fun h => ?_,attains_of_escape hu hb hf⟩,fun h => ?_, ?_⟩
  · obtain ⟨u,hs,hu⟩ := hd hb hf h A ha
    exact loss_to_escape hst hm ht hc hz hp hb hf ha hs hu
  · obtain ⟨u,hs,hu⟩ := hd hb hf h A ha
    exact moderate_of_concentration hst hf ha hs ((loss_iff hm ht hb hf ha hs).mp hu)
  · intro T hT
    refine ⟨⟨fun h => hd hb hf h T hT, ?_⟩,fun _ hs => loss_iff hm ht hb hf hT hs⟩
    rintro ⟨u,hs,hl⟩
    exact attains_of_escape hu hb hf (loss_to_escape hst hm ht hc hz hp hb hf hT hs hl)

end Transition
end Diagonal
