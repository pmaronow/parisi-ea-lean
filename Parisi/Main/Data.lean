module
public import Parisi.Core.Interface
public import Parisi.Spatial.Spectrum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi.Main

inductive Pattern where
  | same
  | share
  | separate

def Pattern.labels : Pattern → ℕ × ℕ
  | .same => (0,1)
  | .share => (0,2)
  | .separate => (2,3)

variable {V : Type} {d : Dim} {L : Side} {k : ℕ}

def mixed (P : Ensemble V) (x y : V) (c : Pattern) : ℝ :=
  average P fun σ => u σ 0 1 x * u σ c.labels.1 c.labels.2 y

def neighborMixed (p : Parameters) (x y : Torus d L) (c : Pattern) : ℝ :=
  average (finite p d L) fun σ => (window (neighbors x) σ 0 1).val *
    (window (neighbors y) σ c.labels.1 c.labels.2).val

def pairTest (f : Signed → ℝ) (c : Pattern) (R : Arr) : ℝ :=
  f (R 0 1) * f (R c.labels.1 c.labels.2)

def pairMoment (Λ : Law Arr) (c : Pattern) : ℝ :=
  ∫ R, pairTest Subtype.val c R ∂Λ.toMeasure

def LocalLaw (p : Parameters) (Λ : Law Arr) : Prop :=
  ∀ n (f : C(Block 1 n, ℝ)) (ε : ℝ), 0 < ε →
    ∀ᶠ d in atTop, ∀ (L : Side) (x : Torus d L),
      |average (finite p d L) (fun σ => f (block n (window (neighbors x) σ))) -
        (∫ R, f (block n R) ∂Λ.toMeasure)| ≤ ε

def Near (D : V → V → ℕ) (r : ℝ) (x y : V) : Prop :=
  1 ≤ D x y ∧ (D x y : ℝ) ≤ r

def MixedLaw (p : Parameters) (Λ : Law Arr) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
    ∀ (L : Side) (x y : Torus d L), Near torusDist (scale d a) x y →
      ∀ c, |mixed (finite p d L) x y c - pairMoment Λ c| ≤ ε

def centerError (p : Parameters) (A : Window (Torus d L)) (x : Torus d L) (i j : ℕ) : ℝ :=
  average (finite p d L) fun σ =>
    ((window A σ i j).val - (window (neighbors x) σ i j).val)^2

def CloseWindows (p : Parameters) (L : Dim → Side)
    (A : ∀ d, Fin k → Window (Torus d (L d))) : Prop :=
  ∃ x : ∀ d, Torus d (L d), ∀ l i j,
    Tendsto (fun d => centerError p (A d l) (x d) i j) atTop (𝓝 0)

def weightDiff (A : Window (Torus d L)) (x y : Torus d L) : ℝ :=
  (if y ∈ A.val then (A.val.card : ℝ)⁻¹ else 0) - torusK d L x y

def TorusWindows (p : Parameters) (Λ : Law Arr) : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d))),
    Admissible (fun _ => torusDist) A →
      jointConvergence (fun d => finite p d (L d)) A Λ

def FinitePairControl (p : Parameters) (a ε : ℝ) (d : Dim) : Prop :=
  ∀ (L : Side) (x y : Torus d L), Near torusDist (scale d a) x y →
    pairBound p (finite p d L) x y ε

def InfinitePairControl (p : Parameters) (a ε : ℝ) (d : Dim) : Prop :=
  ∀ (P : Periodic p d) (x y : Lattice d), Near latticeDist (scale d a) x y →
    pairBound p (infinite P) x y ε

def Quenched {S : Dim → Type} (P : ∀ d, Ensemble (S d))
    (A : ∀ d, Fin k → Window (S d)) (Q : Law (Law Signed)) : Prop :=
  ∀ f : C(Fin k → Law Signed, ℝ),
    Tendsto (fun d => ∫ G, f (fun i => conditional (A d i) G) ∂(P d).toMeasure)
      atTop (𝓝 (∫ M, f M ∂(diagLaw k Q).toMeasure))

def QSupport (ν : OrderLaw) (Q : Law (Law Signed)) : Prop :=
  ∀ᵐ G ∂Q.toMeasure, G.toMeasure.support = (onSigned ν).toMeasure.support

def FourMoments (ν : OrderLaw) (Λ : Law Arr) : Prop :=
  IsCascade ν Λ ∧ ∀ f : C(Signed, ℝ),
    let m := ∫ x, f x ∂(onSigned ν).toMeasure
    let w := ∫ x, f x ^ 2 ∂(onSigned ν).toMeasure
    (∫ R, pairTest f .share R ∂Λ.toMeasure) = (w + m^2) / 2 ∧
    (∫ R, pairTest f .separate R ∂Λ.toMeasure) = (w + 2 * m^2) / 3

def DLRResidual (p : Parameters) (A : Finset (Lattice d)) (s : Spin A)
    (D : Set (Spin (Lattice d))) (z : Joint d) : ℝ :=
  z.2.toMeasure.real (cylinder A s ∩ D) -
    ∫ σ in D, specification p z.1 A σ s ∂z.2.toMeasure

end Parisi.Main
