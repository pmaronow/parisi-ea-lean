module
public import Parisi.WindowTransfer.Statements.Bound

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi

def WTDiagIntegralStatement : Prop :=
  ∀ (k : ℕ) (Λ : Law Arr) (g : C(Fin k → Arr, ℝ)),
    (∫ R, g R ∂(diagLaw k Λ).toMeasure) = ∫ R, g (fun _ => R) ∂Λ.toMeasure

def WTTestTransportStatement : Prop :=
  ∀ (k : ℕ) (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (A : ∀ d, Fin k → Window (S d)) (Λ : Law Arr) (μ : Dim → Law (Fin k → Arr)),
    (∀ d (g : C(Fin k → Arr, ℝ)), (∫ R, g R ∂(μ d).toMeasure) =
      average (P d) (fun σ => g fun l => window (A d l) σ)) →
    (∀ g : C(Fin k → Arr, ℝ), (∫ R, g R ∂(diagLaw k Λ).toMeasure) =
      ∫ R, g (fun _ => R) ∂Λ.toMeasure) →
    (TestBlocks (C := 1) μ (diagLaw k Λ) ↔
      ∀ (n : ℕ) (f : C(Fin k → Block 1 n, ℝ)),
        Tendsto (fun d => average (P d) (fun σ => f fun l => block n (window (A d l) σ)))
          atTop (𝓝 (∫ R, f (fun _ => block n R) ∂Λ.toMeasure)))

def WTJointCriterionStatement : Prop :=
  ∀ (k : ℕ) (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (A : ∀ d, Fin k → Window (S d)) (Λ : Law Arr),
    jointConvergence P A Λ ↔
      ∀ (n : ℕ) (f : C(Fin k → Block 1 n, ℝ)),
        Tendsto (fun d => average (P d) (fun σ => f fun l => block n (window (A d l) σ)))
          atTop (𝓝 (∫ R, f (fun _ => block n R) ∂Λ.toMeasure))

def WTSingletonStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (A : ∀ d, Window (S d)) (Λ : Law Arr),
    jointConvergence P (fun d (_ : Fin 1) => A d) Λ →
    ∀ n (f : C(Block 1 n, ℝ)),
      Tendsto (fun d => average (P d) (fun σ => f (block n (window (A d) σ))))
        atTop (𝓝 (∫ R, f (block n R) ∂Λ.toMeasure))

end Parisi
