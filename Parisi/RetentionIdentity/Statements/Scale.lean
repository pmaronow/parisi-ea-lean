module
public import Parisi.RetentionIdentity.Statements.Edges

@[expose] public section
noncomputable section
namespace Parisi
open Local Contracts

def riMidpointStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (v : Edge V → ℝ),
    (∀ j, 0 ≤ h j) → (∀ e, 0 ≤ v e) →
    HasDerivAt (fun u => free h (fun e => u * (2 * v e))) (riRate h v) (1 / 2 : ℝ)

def riMidpointStepStatement : Prop :=
  ConcavityStatement → riMidpointStatement

def riReciprocalStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (v : Edge V → ℝ),
    (∀ j, 0 ≤ h j) → (∀ e, 0 ≤ v e) → ∀ a : ℝ, 0 < a →
    HasDerivAt (fun x => free h (fun e => a / x * v e)) (-(riRate h v) / (2 * a)) a

def riChainStepStatement : Prop :=
  riMidpointStatement → riReciprocalStatement

def riVarianceSignStatement : Prop :=
  ∀ (V : Type) (p : Parameters) (K : Profile V), ValidProfile K →
    ∀ e, 0 ≤ riVariance p K e

def riScalePathStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (s : Finset V) (a : ℝ), 0 < a → ∀ x : ℝ,
    riD p (retained K x s) =
      free (fun _ => p.γ) (fun e => a / x * riVariance p (retained K a s) e)

def riScaleDerivativeStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V), ValidProfile K → ∀ (s : Finset V) (a : ℝ), 0 < a →
    HasDerivAt (fun x => riD p (retained K x s))
      (-(s.card : ℝ) * correction p (retained K a s) / a) a

end Parisi
