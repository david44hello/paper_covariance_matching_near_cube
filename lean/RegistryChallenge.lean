-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

/-! Standalone comparison statements. The proofs are in the solution
module. All densities are relative to Lebesgue measure. -/

namespace Diagonal

/-! All densities here are relative to Lebesgue measure. Thus on the cube the
paper's relative density is the Lebesgue density times the cube volume. -/
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Density (n : ℕ) := V n → ℝ
abbrev Frame (n : ℕ) := V n ≃ₗ[ℝ] V n
variable {n : ℕ}

def Q (n : ℕ) : Set (V n) := {x | ∀ i, |x i| ≤ 1}
def uniform (K : Set (V n)) : Density n :=
  K.indicator (fun _ => (volume.real K)⁻¹)
def cube (n : ℕ) := uniform (Q n)
def Body (K : Set (V n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def SymmetricBody (K : Set (V n)) : Prop := Body K ∧ ∀ x, x ∈ K ↔ -x ∈ K

/-- The upper semicontinuous representative of a log-concave probability density. -/
structure IsLaw (f : Density n) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  upper : UpperSemicontinuous f
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

def OnCube (f : Density n) : Prop := ∀ x, x ∉ Q n → f x = 0
def Peak (f : Density n) (p : ℝ) : Prop := ∀ᵐ x ∂volume, f x ≤ cube n x / p
def EvenLaw (f : Density n) : Prop := ∀ x, f (-x) = f x
def mean (f : Density n) : V n := fun i => ∫ x, x i * f x
def Centered (f : Density n) : Prop := mean f = 0
def meanNorm (f : Density n) : ℝ := Real.sqrt (∑ i, mean f i ^ 2)
def cov (f : Density n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, (x - mean f) i * (x - mean f) j * f x
def UnitVar (f : Density n) : Prop := ∀ i, cov f i i = 1 / 3
def Isotropic (f : Density n) : Prop := (3 : ℝ) • cov f = 1
def Pair (f : Density n) (ρ : ℝ) : Prop :=
  ∀ i j, i ≠ j → |cov f i j| ≤ ρ * Real.sqrt (cov f i i * cov f j j)
def covError (f : Density n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (((3 : ℝ) • cov f - 1) i j) ^ 2)
def Z (f : Density n) : ℝ := n - 3 * (cov f).trace
def J (f : Density n) : ℝ := ∫ x, (Real.sqrt (f x) - Real.sqrt (cube n x)) ^ 2
def linearError (f : Density n) : ℝ :=
  ∫ x, |f x - cube n x - 3 * (∑ i, mean f i * x i) * cube n x|
def tv (f g : Density n) : ℝ := (∫ x, |f x - g x|) / 2
def G (f : Density n) : ℝ :=
  2 * (-(∫ x, f x * Real.log (f x))) - (n : ℝ) * Real.log 12 - Real.log (cov f).det
def escape (f : Density n) : ℝ := ∫ x in (Q n)ᶜ, f x
def coordEscape (f : Density n) (i : Fin n) : ℝ := ∫ x in {x | 1 < |x i|}, f x

def reference (A : Frame n) := uniform (A '' Q n)
def Matched (f : Density n) (A : Frame n) : Prop := cov (reference A) = cov f
def d (f : Density n) : ℝ := ⨅ A : Frame n, tv f (reference A)
def dc (f : Density n) : ℝ := ⨅ A : {A : Frame n // Matched f A}, tv f (reference A.val)
def ec (f : Density n) : ℝ :=
  ⨅ A : {A : Frame n // Matched f A}, ∫ x in (A.val '' Q n)ᶜ, f x

def radius (p : ℝ) := 1 - Real.sqrt (1 - p)
def modelZ (p : ℝ) := 4 * radius p ^ 2 * (1 - radius p) ^ 2 / p
def strip (p : ℝ) (i j : Fin n) (s : Bool) : Set (V n) :=
  Q n ∩ {x | |x i + (if s then x j else -x j)| ≤ 2 * radius p}
def IsStrip (K : Set (V n)) (p : ℝ) : Prop :=
  ∃ (i j : Fin n) (s : Bool), i ≠ j ∧ K = strip p i j s
def deltaDist (f : Density n) (p : ℝ) : ℝ :=
  ⨅ a : {a : Fin n × Fin n × Bool // a.1 ≠ a.2.1},
    tv f (uniform (strip p a.val.1 a.val.2.1 a.val.2.2))

def scale (n : ℕ) (p : ℝ) := Real.sqrt n * p * Real.log (1 / p)
def Phi (b : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(b / (2 * Real.sqrt 3)) * |x|) ∂ProbabilityTheory.gaussianReal 0 1
def mStar (t : ℝ) : ℝ :=
  ∫ x : ℝ, |x| * Real.exp (-t * |x|) ∂ProbabilityTheory.gaussianReal 0 1
def Regime (f : ∀ n, Density n) (b : ℝ) : Prop :=
  (∀ᶠ n in atTop, IsLaw (f n) ∧ Centered (f n) ∧ 0 < d (f n)) ∧
  Tendsto (fun n => d (f n)) atTop (𝓝 0) ∧
  Tendsto (fun n => scale n (d (f n))) atTop (𝓝 b)
def UniformSymmetric (f : ∀ n, Density n) : Prop :=
  ∀ᶠ n in atTop, ∃ K : Set (V n), SymmetricBody K ∧ f n = uniform K

namespace Affinity
def L (u x : V n) : ℝ := ∑ j, u j * x j
def N (u : V n) := Real.sqrt (∑ j, u j ^ 2)
end Affinity

namespace Paths.Transport
variable {X : Type} [MeasurableSpace X]
def expect (P : ProbabilityMeasure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂(P : Measure X)

abbrev Box (ι : Type) := ι → Icc (-1 : ℝ) 1
abbrev Law (ι : Type) := ProbabilityMeasure (Box ι)
abbrev Joint (ι : Type) := ProbabilityMeasure (Box ι × Box ι)
variable {ι : Type} [Fintype ι]

def coordinate (i : ι) (x : Box ι) : ℝ := (x i).val
def mid (z : Box ι × Box ι) : Box ι := fun i =>
  ⟨((z.1 i).val + (z.2 i).val) / 2, by
    constructor
    · linarith [(z.1 i).property.1, (z.2 i).property.1]
    · linarith [(z.1 i).property.2, (z.2 i).property.2]⟩
def displacement (i : ι) (z : Box ι × Box ι) : ℝ :=
  coordinate i z.1 - coordinate i z.2
def bary (A : Law ι) (i : ι) : ℝ := expect A (coordinate i)
def rawCost (P : Joint ι) : ℝ :=
  expect P (fun z => ∑ i, displacement i z ^ 2)

def coordinateCost (P : Joint ι) (i : ι) : ℝ :=
  expect P (fun z => (displacement i z - expect P (displacement i)) ^ 2)

def centeredCost (P : Joint ι) : ℝ := ∑ i, coordinateCost P i

/-- Both marginals are specified against every continuous real test. -/
def Couples (P : Joint ι) (A B : Law ι) : Prop :=
  ∀ f : Box ι → ℝ, Continuous f →
    expect P (fun z => f z.1) = expect A f ∧
    expect P (fun z => f z.2) = expect B f

/-- The midpoint test uses the same coupled sample in every coordinate. -/
def MidTests (P : Joint ι) (O : Law ι) (γ : ℝ) : Prop :=
  ∀ f : Box ι → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    expect P (fun z => f (mid z)) ≤ Real.exp γ * expect O f
def centeredW2Sq (A B : Law ι) : ℝ :=
  ⨅ p : {p : Joint ι // Couples p A B}, centeredCost p.val

structure UniformChord (A B O : Law ι) (γ K : ℝ) : Prop where
  path : centeredW2Sq A B ≤ K
  midpoint : ∃ P : Joint ι, Couples P A B ∧
    (∀ Q : Joint ι, Couples Q A B → rawCost P ≤ rawCost Q) ∧
    MidTests P O γ
def speed (g : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (g t)

def pathLength (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in Icc a b, speed g t
def gap (v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (v a + v b) / 2 - v ((a + b) / 2)
end Paths.Transport

namespace Paths
open Transport
/-- On `I`, the measure records increments of the right derivative of `V`.
On `I`, `g` is the density of its absolutely continuous part. Openness is a separate hypothesis. -/
def Curvature (I : Set ℝ) (V g : ℝ → ℝ) : Prop :=
  ConvexOn ℝ I V ∧ Measurable g ∧ ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
    (∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      μ.real (Ioc a b) = derivWithin V (Ioi b) b - derivWithin V (Ioi a) a) ∧
    ∀ᵐ t ∂volume.restrict I, g t = (μ.rnDeriv volume t).toReal

variable {ι : Type} [Fintype ι]

def coords (x : Transport.Box ι) (i : ι) := coordinate i x

def CovBound (A : Law ι) (R : ℝ) : Prop :=
  ∀ u : ι → ℝ, expect A (fun x => (∑ i, u i * (coordinate i x - bary A i)) ^ 2)
    ≤ R * ∑ i, u i ^ 2

/-- Compact convex sections with nonempty interior in a cube. The additive constant in V accounts for
the normalization of the lifted volumes. -/
structure UniformFamily (a b R : ℝ) (A : ℝ → Law ι) (V g : ℝ → ℝ) where
  I : Set ℝ
  op : IsOpen I
  interval : Convex ℝ I
  sub : Icc a b ⊆ I
  K : ℝ → Set (ι → ℝ)
  compact : ∀ t ∈ I, IsCompact (K t)
  inside : ∀ t ∈ I, ∀ x ∈ K t, ∀ i, |x i| ≤ 1
  full : ∀ t ∈ I, (interior (K t)).Nonempty
  interpolate : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ K s, ∀ y ∈ K t,
    ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q=1 → p • x + q • y ∈ K (p*s + q*t)
  uniform : ∀ t ∈ I, ∀ W : (ι → ℝ) → ℝ, Continuous W →
    expect (A t) (fun x => W (coords x)) = (∫ x in K t, W x) / volume.real (K t)
  potential : ∃ c : ℝ, ∀ t ∈ I, V t = c - Real.log (volume.real (K t))
  curvature : Curvature I V g
  cov : ∀ t ∈ Icc a b, CovBound (A t) R

/-- Goel, DOI 10.5281/zenodo.25675795, Lemma 4.1, path-cost and midpoint parts only, for the
bounded sections used here. R is any common covariance upper bound.
The constant C is uniform in the dimension. -/
def Projection41 (C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {a b R : ℝ} (A : ℝ → Law ι) (V g : ℝ → ℝ),
    a < b → 0 ≤ R → UniformFamily a b R A V g →
      UniformChord (A a) (A b) (A ((a+b)/2)) (gap V a b) (C * R * pathLength a b g ^ 2)
end Paths

namespace PoincareApplication
open Affinity
def grad (F : Density n) (x : V n) : V n :=
  fun i => fderiv ℝ F x (Pi.single i 1)

/-- Every centered projection has second moment at most R² times the
squared Euclidean length of its direction. -/
def Operator (f : Density n) (R : ℝ) : Prop :=
  ∀ v : V n, Integrable (fun x => L v (x - mean f) ^ 2 * f x) ∧
    (∫ x, L v (x - mean f) ^ 2 * f x) ≤ R ^ 2 * N v ^ 2

/-- Song--Zhang, Theorem 6.1, in covariance-normalized form.
One positive constant works in every dimension. -/
def Poincare (P : ℝ) : Prop :=
  0 < P ∧ ∀ {m : ℕ} {g : Density m}, IsLaw g → ∀ R : ℝ, 0 < R → Operator g R →
    ∀ F : Density m, ContDiff ℝ 1 F → HasCompactSupport F →
      (∫ x, F x ^ 2 * g x) ≤ (∫ x, F x * g x) ^ 2 +
        P * R ^ 2 * (∫ x, N (grad F x) ^ 2 * g x)
end PoincareApplication

namespace Escape
def LocalTV : Prop := ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
  ∀ {n : ℕ}, 1 ≤ n → ∀ {f : Density n}, IsLaw f → Centered f → EvenLaw f →
    d f ≤ r → c * d f ≤ G f
def LinearTheorem : Prop := ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} [NeZero m] (f : Density m), IsLaw f → OnCube f → Pair f ρ →
    linearError f ≤ C * Z f ∧ tv f (cube m) ≤ C * (Z f + meanNorm f)
def Conclusion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ {f : Density n}, IsLaw f → Centered f → UnitVar f → Pair f ρ →
      escape f ≤ tv f (cube n) ∧ tv f (cube n) ≤ C * escape f ∧
      (escape f ≤ δ →
        (∑ i, coordEscape f i) ≤ 2 * escape f ∧
        (∑ i, coordEscape f i) + covError f ^ 2 ≤ C * escape f ∧
        G f ≤ C * escape f ∧ (EvenLaw f → c * d f ≤ G f))
end Escape

/-- Both density estimates, their centered forms and the two separation criteria. -/
def DensityEstimates (p₀ c C : ℝ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {f : Density n} {p : ℝ},
  IsLaw f → OnCube f → 0 < p → p ≤ 1 → Peak f p →
  c * p * J f ≤ Z f ∧
  (Centered f → c * p * tv f (cube n) ≤ Z f) ∧
  (p ≤ p₀ →
    min (c * J f) (modelZ p + c * p * deltaDist f p ^ 2) ≤ Z f ∧
    (Centered f → min (c * tv f (cube n)) (modelZ p + c * p * deltaDist f p ^ 2) ≤ Z f) ∧
    (C * Real.sqrt p ≤ tv f (cube n) → modelZ p + c * p * deltaDist f p ^ 2 ≤ Z f) ∧
    (Centered f → C * p ≤ tv f (cube n) → modelZ p + c * p * deltaDist f p ^ 2 ≤ Z f))

/-- The stability and both directions of rigidity in Theorem 1.1.
The value agrees with Z for strips on distinct coordinates at 0 < p ≤ p₀ < 1. -/
def SmallVolumeStrips (p₀ c : ℝ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {K : Set (V n)} {p : ℝ},
    Body K → K ⊆ Q n → volume.real K / 2^n = p → 0 < p → p ≤ p₀ →
    4 * radius p^2 * (1-radius p)^2 + c * p^2 * deltaDist (uniform K) p ^ 2 ≤
      p * Z (uniform K) ∧
    (Z (uniform K) = modelZ p ↔ IsStrip K p) ∧
    ∀ i j : Fin n, i ≠ j → ∀ s : Bool,
      volume.real (strip p i j s) / 2^n = p ∧
      Z (uniform (strip p i j s)) = modelZ p ∧
      ((cov (uniform K)).trace = (cov (uniform (strip p i j s))).trace ↔ IsStrip K p)

/-- Decreasing either exponent to any smaller real number while fixing the other
makes the proposed stronger bound fail for every positive constant
and every positive volume cutoff, already for centrally symmetric bodies. -/
def StripSharpness : Prop :=
  ∀ {α p₀ c : ℝ}, α < 2 → 0 < p₀ → 0 < c →
    (∃ (p : ℝ) (K : Set (V 2)), 0 < p ∧ p < 1 ∧ p ≤ p₀ ∧
      SymmetricBody K ∧ K ⊆ Q 2 ∧ volume.real K / 2^2 = p ∧
      0 < deltaDist (uniform K) p ∧
      p * Z (uniform K) < 4 * radius p^2 * (1-radius p)^2 +
        c * p^α * deltaDist (uniform K) p ^ 2) ∧
    (∃ (p : ℝ) (K : Set (V 2)), 0 < p ∧ p < 1 ∧ p ≤ p₀ ∧
      SymmetricBody K ∧ K ⊆ Q 2 ∧ volume.real K / 2^2 = p ∧
      0 < deltaDist (uniform K) p ∧
      p * Z (uniform K) < 4 * radius p^2 * (1-radius p)^2 +
        c * p^2 * deltaDist (uniform K) p ^ α)

end Diagonal

namespace LogConcaveEntropy278.Affine
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) (b : Vec n) {f : Vec n → ℝ}

/-- Matrix of the linear part in the standard basis. -/
def mat : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (A : Vec n →ₗ[ℝ] Vec n)
/-- Density of the image under `x ↦ A x + b`. -/
def transform (f : Vec n → ℝ) : Vec n → ℝ :=
  fun y => f (A.symm (y - b)) / |(A : Vec n →ₗ[ℝ] Vec n).det|
end LogConcaveEntropy278.Affine

namespace Diagonal
namespace Transition
open LogConcaveEntropy278.Affine (mat transform)
abbrev Family := ∀ n : ℕ, Density n
abbrev Basis := ∀ n : ℕ, Frame n

/-- Orthogonal images include both orientations. -/
def Orthogonal {n : ℕ} (A : Frame n) := mat A * (mat A).transpose = 1
def ratio (a b : ℕ → ℝ) : Prop := Tendsto (fun n => a n / b n) atTop (𝓝 1)
def small (a : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 0)
def order (n : ℕ) (a : ℝ) := a * min (n : ℝ) (Real.log (1 / a))
def matchedOrder (n : ℕ) (a : ℝ) :=
  min 1 (Real.sqrt n * a * min (n : ℝ) (Real.log (Real.exp 1 / a)))
def moderate (a : ℕ → ℝ) :=
  Tendsto (fun n => Real.log (1 / a n) / n) atTop (𝓝 0)
def entropyScale (x : ℝ) := x * Real.log (1/x)
def dimensionless (f : Family) (n : ℕ) := scale n (d (f n))

/-- Theorem 13.1. All comparisons use absolute constants. For laws with covariance one third of the identity
the constrained references in ec are precisely the orthogonal images. -/
def RotationClaim : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℕ → ℝ, small a → ∃ f : Family,
    UniformSymmetric f ∧ (∀ᶠ n in atTop, Isotropic (f n)) ∧
    ratio (fun n => d (f n)) a ∧
    (∀ᶠ n in atTop, c * order n (a n) ≤ G (f n) ∧ G (f n) ≤ C * order n (a n)) ∧
    Tendsto (fun n => G (f n)) atTop (𝓝 0) ∧
    (moderate a → ratio (fun n => G (f n)) (fun n => (4/5) * entropyScale (a n))) ∧
    (∀ᶠ n in atTop, c * matchedOrder n (a n) ≤ dc (f n) ∧
      c * matchedOrder n (a n) ≤ ec (f n)) ∧
    (Tendsto (fun n : ℕ => Real.sqrt n * a n * Real.log (Real.exp 1 / a n)) atTop atTop →
      Tendsto (fun n => ec (f n)) atTop (𝓝 1))

def diagProj {n : ℕ} (x : V n) := (∑ i, x i) / Real.sqrt n
def twoCaps (n : ℕ) (t : ℝ) : Set (V n) := Q n ∩ {x | |diagProj x| ≤ t}
def survival {n : ℕ} (f : Density n) (A : Frame n) := ∫ x in A '' Q n, f x
def bestSurvival {n : ℕ} (f : Density n) :=
  ⨆ A : {A : Frame n // Orthogonal A}, survival f A.val

/-- A positive definite whitening matrix is the inverse positive square root
of the scaled covariance. The body is the corresponding linear image. -/
def TwoCapFamily (a t : ℕ → ℝ) (A : Basis) (f : Family) : Prop :=
  ∀ᶠ n in atTop, 0 < t n ∧
    (∫ x in {x | t n < |diagProj x|}, cube n x) = a n ∧
    (mat (A n)).PosDef ∧
    mat (A n) * ((3:ℝ) • cov (uniform (twoCaps n (t n)))) * mat (A n) = 1 ∧
    f n = uniform (A n '' twoCaps n (t n))

/-- Proposition 14.1, including the identity-frame and finite-dimensional formulas. -/
def OverlapClaim : Prop :=
  ∀ (a t : ℕ → ℝ) (A : Basis) (f : Family) (b : ℝ), small a → 0 < b →
    Tendsto (fun n => scale n (a n)) atTop (𝓝 b) → TwoCapFamily a t A f →
    Tendsto (fun n => bestSurvival (f n)) atTop (𝓝 (Phi b)) ∧
    Tendsto (fun n => 1 - dc (f n)) atTop (𝓝 (Phi b)) ∧
    Tendsto (fun n => ∫ x in Q n, f n x) atTop (𝓝 (Phi b)) ∧
    (∀ᶠ n in atTop, 1 - dc (f n) =
      min 1 (Real.exp (G (f n) / 2)) * bestSurvival (f n))

def initial (b : ℝ) := b = 0 ∨ 0 < b ∧ mStar 0 / 3 ≤ mStar (b / (2 * Real.sqrt 3))
def bound (b : ℝ) := if b = 0 then 1 / Real.sqrt (6 * Real.pi) else 1 - Phi b
def cost (f : Family) (b : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  if b = 0 then v n / dimensionless f n else v n
def distance (f : Family) (b : ℝ) := cost f b (fun n => dc (f n))
def leastEscape (f : Family) (b : ℝ) := cost f b (fun n => ec (f n))
def attains (b : ℝ) (v : ℕ → ℝ) := Tendsto v atTop (𝓝 (bound b))
def upper (b : ℝ) (v : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, v n ≤ bound b + ε

/-- Theorem 15.1. The eventual bound formulation also covers a possible
unbounded sequence of ratios at zero without using a default real limsup. -/
def ProfileClaim : Prop :=
  ∀ b, initial b →
    (∀ f : Family, Regime f b → upper b (distance f b) ∧ upper b (leastEscape f b)) ∧
    ∃ f : Family, Regime f b ∧ attains b (distance f b) ∧ attains b (leastEscape f b)

def Signed {n : ℕ} (u : V n) := ∀ i, |u i| = 1 / Real.sqrt n
def projVar {n : ℕ} (f : Density n) (u : V n) :=
  ∑ i, ∑ j, u i * cov f i j * u j
def eta (f : Family) (n : ℕ) := tv (f n) (cube n)
def reframe (f : Family) (A : Basis) : Family := fun n => transform (A n) 0 (f n)
def Near (f : Family) (A : Basis) :=
  ratio (eta (reframe f A)) (fun n => d (f n))
def diagonalLoss (f : Family) (u : ∀ n, V n) : Prop :=
  ratio (fun n => 1 - 3 * projVar (f n) (u n))
    (fun n => 2 * entropyScale (eta f n))
def omitted {n : ℕ} (f : Density n) : Density n :=
  fun x => max (cube n x - f x) 0 / tv f (cube n)
def normalizedProj {n : ℕ} (f : Density n) (u x : V n) :=
  |∑ i, u i * x i| / Real.sqrt ((2/3) * Real.log (1 / tv f (cube n)))
def concentrated (f : Family) (u : ∀ n, V n) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
    ∫ x in {x | ε < |normalizedProj (f n) (u n) x - 1|}, omitted (f n) x) atTop (𝓝 0)

/-- Proposition 15.2. In any linear coordinates with cube distance divided by d tending to one,
loss and concentration refer to the same sequence of signed diagonals. -/
def RigidityClaim : Prop :=
  ∀ b, initial b → ∀ f : Family, Regime f b →
    (attains b (distance f b) ↔ attains b (leastEscape f b)) ∧
    (attains b (distance f b) → moderate (fun n => d (f n))) ∧
    ∀ A, Near f A →
      (attains b (distance f b) ↔ ∃ u : ∀ n, V n,
        (∀ᶠ n in atTop, Signed (u n)) ∧ diagonalLoss (reframe f A) u) ∧
      (∀ u : ∀ n, V n, (∀ᶠ n in atTop, Signed (u n)) →
        (diagonalLoss (reframe f A) u ↔ concentrated (reframe f A) u))

def price (f : Family) (n : ℕ) := G (f n) / entropyScale (d (f n))

/-- Corollary 15.3. The examples for sharpness have both limits. -/
def PriceClaim : Prop :=
  ∀ b, initial b →
    (∀ f : Family, Regime f b → attains b (distance f b) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 4/5 - ε ≤ price f n) ∧
    ∃ f : Family, UniformSymmetric f ∧ Regime f b ∧ attains b (distance f b) ∧
      attains b (leastEscape f b) ∧ Tendsto (price f) atTop (𝓝 (4/5))
end Transition

open ProbabilityTheory Matrix
abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev normalVec (k : ℕ) : Measure (V k) :=
  Measure.pi (fun _ : Fin k => gaussianReal 0 1)

structure GaussianModel where
  k : ℕ
  hk : 0 < k
  p : V k
  positive : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  C : Sq k
  psd : C.PosSemidef
  tr : C.trace = 1

variable {k : ℕ}
abbrev Skew (k : ℕ) := {W : Sq k // Wᵀ = -W}
def kernel16 (b : ℝ) (p y : V k) : ℝ :=
  Real.exp (-(b / (2 * Real.sqrt 3)) * (∑ i, Real.sqrt (p i) * |y i|))

def payoff (b : ℝ) (p : V k) (A : Sq k) : ℝ :=
  ∫ g, kernel16 b p (A *ᵥ g) ∂normalVec k

def F (b : ℝ) (p : V k) (C : Sq k) : ℝ :=
  ⨆ W : Skew k, payoff b p (C + W.val)

def Psi (b : ℝ) : ℝ := ⨅ M : GaussianModel, F b M.p M.C

namespace Envelope
abbrev Laws := ∀ n, Density n
def Realizes (b a : ℝ) : Prop :=
  ∃ f : ∀ n, Density n, Regime f b ∧ UniformSymmetric f ∧
    Tendsto (fun n => 1 - dc (f n)) atTop (𝓝 a)
def EnvelopeClaim : Prop :=
  (∀ b : ℝ, 0 < b →
    (∀ f : Laws, Regime f b →
      Tendsto (fun n => dc (f n) - ec (f n)) atTop (𝓝 0) ∧
      Psi b ≤ liminf (fun n => 1 - dc (f n)) atTop) ∧
    (∀ M : GaussianModel, Realizes b (F b M.p M.C)) ∧
    Realizes b (Psi b) ∧
    Psi b ≤ ⨅ k : {k : ℕ // 1 ≤ k}, Phi (b / (k.val : ℝ) ^ (3 / 2 : ℝ)) ^ k.val) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : ℝ, 1 ≤ b →
    c * b ^ (2 / 3 : ℝ) ≤ -Real.log (Psi b) ∧
    -Real.log (Psi b) ≤ C * b ^ (2 / 3 : ℝ))
end Envelope
end Diagonal

namespace Diagonal.Paper
open Asymptotics

/-- Theorem A. -/
theorem headline :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ → ℝ, Transition.small a →
      ∃ K : ∀ n, Set (V n), (∀ n, SymmetricBody (K n)) ∧
        Transition.ratio (fun n => d (uniform (K n))) a ∧
        (∀ᶠ n in atTop, c * Transition.matchedOrder n (a n) ≤ dc (uniform (K n))) ∧
        (Tendsto (fun n => scale n (a n)) atTop atTop →
          Tendsto (fun n => dc (uniform (K n))) atTop (𝓝 1)) :=
  by sorry

/-- Theorem 1.1. -/
theorem strips {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    (∃ p c, 0 < p ∧ p < 1 ∧ 0 < c ∧ SmallVolumeStrips p c) ∧ StripSharpness :=
  by sorry

/-- Theorem 1.2. -/
theorem peak {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    ∃ p c M, 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < M ∧ DensityEstimates p c M :=
  by sorry

/-- Theorem 1.3. -/
theorem hellinger {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (f : Density n), IsLaw f → OnCube f →
      Pair f ρ → J f ≤ K * Z f :=
  by sorry

/-- Theorem 1.4. -/
theorem linear {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) :
    Escape.LinearTheorem :=
  by sorry

/-- Theorem 1.5. -/
theorem escape_estimate {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) (hl : Escape.LocalTV) :
    Escape.Conclusion :=
  by sorry

/-- Theorem 11.1. -/
theorem matching :
    (∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
      d g ≤ dc g ∧
      dc g ≤ C * min 1 (Real.sqrt m * d g *
        min (m : ℝ) (Real.log (Real.exp 1 / d g))) ∧
      (d g = 0 → dc g = 0)) ∧
    (∀ u : ∀ k, Density k, (∀ᶠ k in atTop, IsLaw (u k) ∧ Centered (u k)) →
      ((fun k => d (u k)) =o[atTop] (fun k : ℕ => 1 / (Real.sqrt k * Real.log k))) →
      Tendsto (fun k => ec (u k)) atTop (𝓝 0)) :=
  by sorry

/-- Theorem 12.1. -/
theorem gap {C P : ℝ} (hc : 1 ≤ C) (hg : Paths.Projection41 C)
    (hp : PoincareApplication.Poincare P) (hl : Escape.LocalTV) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g →
        tv g (cube m) < η → covError g ≤ C₁ * G g + C₂ * tv g (cube m)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m}, IsLaw g → Centered g → UnitVar g →
        Pair g ρ → escape g < ε → covError g ≤ C * escape g) ∧
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {g : Density m},
      IsLaw g → EvenLaw g → d g < η → dc g ≤ C * min 1 (Real.sqrt m * G g)) :=
  by sorry

/-- Theorem 13.1. -/
theorem rotation :
    Transition.RotationClaim :=
  by sorry

/-- Proposition 14.1. -/
theorem overlap :
    Transition.OverlapClaim ∧
    (∀ {n : ℕ} {K : Set (V n)}, Body K → Isotropic (uniform K) →
      1 - dc (uniform K) = min 1 (Real.exp (G (uniform K) / 2)) * Transition.bestSurvival (uniform K)) :=
  by sorry

/-- Theorem 15.1. -/
theorem profile :
    Transition.ProfileClaim ∧ (∀ b : ℝ, 0 ≤ b → b ≤ 1 → Transition.initial b) :=
  by sorry

/-- Proposition 15.2. -/
theorem rigidity :
    Transition.RigidityClaim :=
  by sorry

/-- Corollary 15.3. -/
theorem price :
    Transition.PriceClaim :=
  by sorry

/-- Theorem 16.1. -/
theorem envelope :
    Envelope.EnvelopeClaim :=
  by sorry

end Diagonal.Paper
