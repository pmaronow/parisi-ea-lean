module
public import Parisi.DiracTests.Statements.Entry
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Main

def DiracIntegrals {V : Type} (P : Ensemble V) (A : Window V) (f : C(Arr, ℝ)) : Prop :=
  let F := fun σ => f (window A σ)
  let h := fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure
  Measurable F ∧ (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
    Measurable h ∧ Integrable h P.toMeasure

def DiracSampleStatement : Prop :=
  ∀ (V : Type) [Countable V] (P : Ensemble V) (A : Window V) (f : C(Arr, ℝ)),
    BorelSpace (Law (Spin V)) → Continuous (window A) →
    Continuous (jointEvaluation (fun _ : Fin 1 => A) (diracAtWindow 0 f)) →
    DiracIntegrals P A f

def DiracMseDefined {V : Type} (p : Parameters) (P : Ensemble V) (A : Window V)
    (i j : ℕ) : Prop :=
  Measurable (replicas (X := Spin V)) ∧
    DiracIntegrals P A (diracCoord (fixedPoint p) i j)

def DiracRegularStatement : Prop :=
  ∀ (V : Type) [Countable V] (p : Parameters) (P : Ensemble V) (A : Window V) (i j : ℕ),
    DiracMseDefined p P A i j

def DiracWindowStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), IsCascade (diracProba (fixedPoint p)) Λ →
    ∀ i j : ℕ, i ≠ j →
    ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
      (k : ℕ) (A : ∀ d, Fin k → Window (S d)), jointConvergence P A Λ →
      ∀ l : Fin k, (∀ d, DiracMseDefined p (P d) (A d l) i j) ∧
        Tendsto (fun d => mse p (P d) (A d l) i j) atTop (𝓝 0)

def DiracLocalStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), IsCascade (diracProba (fixedPoint p)) Λ →
    ∀ i j : ℕ, i ≠ j → LocalLaw p Λ →
    (∀ (d : Dim) (L : Side) (x : Torus d L),
      DiracMseDefined p (finite p d L) (neighbors x) i j) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
      ∀ (L : Side) (x : Torus d L), mse p (finite p d L) (neighbors x) i j ≤ ε

end Parisi
